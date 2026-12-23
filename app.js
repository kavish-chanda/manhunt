/* ===== Manhunt v6 — Firebase + MapLibre, five game modes ===== */
import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, signInAnonymously } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getDatabase, ref, onValue, get, set, update, remove, runTransaction, serverTimestamp, push, query, limitToLast }
    from "https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js";
import { firebaseConfig } from "./firebase-config.js";
import { $, esc, fmt, fmtDist, uid, rand, shuffle, avatarHtml, markerFace, color, dist, bearing, compass, destination, circle, sunsetOf, clock, qrUrl } from "./util.js";
import { toast, buzz, beep, flashPing, confetti, notify, askNotify, setSound, setQuiet, soundEnabled, reducedMotion } from "./fx.js";
import {
    MODES, modeOf, isTeamMode, hasPowers, roleName, blankFields, assignRoles, startFields, scanCooldown, fuzzRadius, isOver, outcome, scoresFor,
    receivesPings, pingTargets, isWarned, sharesLocation, shownRole, visibleTo, channelsFor, rowKind, chipText, roleText, rulesFor,
    rcKey, chooseBounty, ghostAllowed, twistPool, dropReward, tallyVotes, trailDistance, BADGES, evalBadges
} from "./modes.js";

const CONFIG = {
    MAX_PLAYERS: 20,
    MIN_PLAYERS: 3,            // set to 1 while testing alone (assassin and bomb need 2+)
    MAP_STYLE: "https://tiles.openfreemap.org/styles/liberty",
    BASE_R: 30, BASE_BUDGET: 90, TRAP_R: 25, MISSION_R: 20, FLAG_R: 20, DROP_R: 20, JAIL_S: 45
};
const DEFAULTS = { mode: "classic", hide: 300, ping: 90, duration: 0, radius: 0, hunters: 0, spy: 1, specials: 0, powers: 1, missions: 0, fuzzy: 0, base: 0, shrink: 0, bounty: 0, drops: 0, twists: 0, alert: 1, fair: 1, ctfTarget: 3, ctfDist: 200, spectate: 0 };
const NUM_KEYS = ["hide", "ping", "duration", "radius", "shrink", "hunters", "spy", "specials", "powers", "missions", "fuzzy", "base", "bounty", "drops", "twists", "alert", "fair", "ctfTarget", "ctfDist", "spectate"];
const PRESETS = { quick: { hide: 180, ping: 60, duration: 900 }, standard: { hide: 300, ping: 90, duration: 1800 }, marathon: { hide: 600, ping: 120, duration: 0 } };
const CHIPS = {
    all: ["Good game!", "Rematch?", "Where is everyone?"],
    hunters: ["On my way", "Spotted one!", "Need backup", "Which way?"],
    hiders: ["Stay low", "They're close", "Moving now", "Great spot here"]
};
const CHAT_NAMES = { all: "Everyone", hunters: "Hunters", hiders: "Hiders", red: "Red team", blue: "Blue team" };
const EMOJIS = ["😎", "🥷", "🦊", "🐺", "🐸", "🦄", "🐙", "🦖", "👻", "🤖", "🔥", "⚡", "🍕", "🌵", "🚀", "🎯"];
const REACTS = ["🔥", "😂", "😱", "👏", "💀"];
const raster = (tiles, attribution, maxzoom) => ({ version: 8, sources: { r: { type: "raster", tiles, tileSize: 256, attribution, maxzoom } }, layers: [{ id: "r", type: "raster", source: "r" }] });
const STYLES = {
    street: { label: "street", style: CONFIG.MAP_STYLE },
    dark: { label: "dark", style: raster(["a", "b", "c"].map(s => `https://${s}.basemaps.cartocdn.com/dark_all/{z}/{x}/{y}.png`), "© OpenStreetMap contributors © CARTO", 19) },
    sat: { label: "satellite", style: raster(["https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}"], "Imagery © Esri and contributors", 19) }
};

/* ---------- State ---------- */
const me = { id: null, name: localStorage.getItem("mh_name") || "", emoji: localStorage.getItem("mh_emoji") || "" };
let currentCode = localStorage.getItem("mh_code") || null;
const joinParam = (new URLSearchParams(location.search).get("join") || "").toUpperCase().slice(0, 5);
let landing = !currentCode && !joinParam;
let game = null, gameLoaded = false, unwatch = null, serverOffset = 0, ready = false, db, auth;
let leaving = false, endingSent = false, lastEventId = null, eventsSeeded = false;
let lastRound = null, lastSig = "", reqSeen = null, boundsWarned = false, coverRound = null, confettiRound = null, statsRound = null, trailRound = null;
let feedHtml = "", radarSig = "", overlaySig = "", bombBusy = false, issuingMission = false, nextDangerAt = 0, nextTickAt = 0, sosSeen = new Set();
let myTrail = [], trapHandled = new Set(), missionDone = false;
const watchParam = (new URLSearchParams(location.search).get("watch") || "").toUpperCase().slice(0, 5);
let spectating = false, viewSpec = false, specMap = null, specMarkers = {}, specFitted = false, posBuf = [];
let lastTwistId = null, twistBusy = false, dropBusy = false, claimBusy = false, ctfBusy = false, pinMode = false, pinLabel = "Check here";
let pinMarkers = {}, liveMarkers = {}, flagMarkers = {}, dropMarker = null, peekUntil = 0, heading = 0, compassOn = false, stealth = false, lastTap = 0;
let nextHeartAt = 0, dangerMsg = "", histSaved = new Set(), endSeenKey = null, endSeenAt = 0, endBadgeIds = [], renderQueued = false;
const ackedRounds = new Set();
const now = () => Date.now() + serverOffset;
const gref = () => ref(db, `games/${currentCode}`);
const plist = g => Object.entries(g.players || {}).map(([id, p]) => ({ id, ...p })).sort((a, b) => (a.joinedAt || 0) - (b.joinedAt || 0));
const S = () => Object.assign({}, DEFAULTS, game && game.settings);
const curMode = () => modeOf(S());
const elapsedNow = () => ((game.pausedAt || now()) - game.startedAt) / 1000;
/* a game event: toast for everyone + a line in the activity feed */
function evt(text, u = {}) { const id = uid(); u.event = { id, text }; u[`log/${id}`] = { text, at: serverTimestamp() }; return u; }
const newPlayer = () => ({ name: me.name, emoji: me.emoji || null, joinedAt: Date.now(), caught: false, ready: false, loc: !!lastPos });

/* ---------- Boot ---------- */
async function init() {
    if (!firebaseConfig.apiKey || !firebaseConfig.databaseURL) {
        $("setup-msg").textContent = "Add your Firebase config to firebase-config.js.";
        showScreen("s-setup"); return;
    }
    try {
        const app = initializeApp(firebaseConfig);
        auth = getAuth(app); db = getDatabase(app);
        await signInAnonymously(auth);
    } catch (e) {
        $("setup-msg").textContent = "Couldn't connect to Firebase. Check that Anonymous sign-in is enabled and your config is correct. (" + e.code + ")";
        showScreen("s-setup"); return;
    }
    me.id = auth.currentUser.uid;
    onValue(ref(db, ".info/serverTimeOffset"), s => { serverOffset = s.val() || 0; });
    ready = true;
    try { if ("serviceWorker" in navigator && window.isSecureContext) navigator.serviceWorker.register("sw.js"); } catch (e) { }
    if (watchParam) { await startSpectate(watchParam); return; }
    if (currentCode) watch(currentCode);
    route();
}
function showScreen(id) { document.querySelectorAll(".screen").forEach(s => s.classList.toggle("active", s.id === id)); }

function watch(code) {
    if (unwatch) unwatch();
    gameLoaded = false; game = null; eventsSeeded = false; lastEventId = null;
    unwatch = onValue(ref(db, `games/${code}`), snap => {
        gameLoaded = true; game = snap.val();
        if (!game) { if (currentCode && !leaving) exitGame("That game no longer exists."); return; }
        game.players = game.players || {};
        scheduleRender();
    });
}
function scheduleRender() { if (renderQueued) return; renderQueued = true; setTimeout(() => { renderQueued = false; render(); }, 0); }
async function startSpectate(code) {
    const g = (await get(ref(db, `games/${code}`))).val();
    if (!g || !(g.settings && g.settings.spectate === 1)) { toast("That game isn't open to spectators."); landing = true; route(); return; }
    spectating = true; currentCode = code; landing = false; watch(code); route();
}
function route() {
    if (!ready) return;
    $("btn-chat").classList.toggle("hidden", !currentCode || !game || spectating);
    if (spectating) { render(); return; }
    if (!currentCode && landing) {
        $("landing-invite").textContent = joinParam ? `You've been invited to game ${joinParam}.` : "";
        $("landing-invite").classList.toggle("hidden", !joinParam);
        showScreen("s-landing"); return;
    }
    if (!me.name) { showScreen("s-name"); return; }
    if (!currentCode) {
        $("hello-name").textContent = me.name;
        if (joinParam && !$("in-code").value) $("in-code").value = joinParam;
        $("invite-hint").textContent = joinParam ? `You've been invited to game ${joinParam}. Tap Join to jump in.` : "";
        $("invite-hint").classList.toggle("hidden", !joinParam);
        showScreen("s-home"); return;
    }
    render();
}

/* ---------- Lobby actions ---------- */
function setName() {
    const v = $("in-name").value.trim();
    if (v.length < 2) { $("err-name").textContent = "Usernames need at least 2 characters."; return; }
    me.name = v; localStorage.setItem("mh_name", v); $("err-name").textContent = ""; route();
}
function enter(code) {
    currentCode = code; localStorage.setItem("mh_code", code); leaving = false; landing = false;
    if (location.search) history.replaceState(null, "", location.pathname);
    watch(code); route(); startTracking();
}
async function createGame() {
    const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
    let code, tries = 0;
    do {
        code = Array.from({ length: 5 }, () => chars[Math.floor(Math.random() * chars.length)]).join("");
        tries++;
    } while ((await get(ref(db, `games/${code}`))).exists() && tries < 10);
    await set(ref(db, `games/${code}`), {
        host: me.id, status: "lobby", round: 0, createdAt: serverTimestamp(), settings: DEFAULTS,
        players: { [me.id]: newPlayer() }
    });
    enter(code);
}
async function joinGame() {
    const code = $("in-code").value.trim().toUpperCase();
    const err = m => { $("err-home").textContent = m; };
    if (code.length !== 5) return err("Enter the 5-character code.");
    let error = null;
    try {
        const res = await runTransaction(ref(db, `games/${code}`), cur => {
            error = null;
            if (cur === null) return null;
            cur.players = cur.players || {};
            if (cur.players[me.id]) return cur;
            if (cur.status !== "lobby") { error = "That game has already started."; return; }
            if (Object.keys(cur.players).length >= CONFIG.MAX_PLAYERS) { error = "That game is full (20 players)."; return; }
            if (Object.values(cur.players).some(p => p.name.toLowerCase() === me.name.toLowerCase())) { error = "Someone in that game already has your username."; return; }
            cur.players[me.id] = newPlayer();
            return cur;
        });
        if (error) return err(error);
        if (!res.snapshot.exists()) return err("No game with that code. Check it and try again.");
    } catch (e) { return err("Couldn't join. Check your connection."); }
    err(""); enter(code);
}
async function leave() {
    if (!currentCode) return;
    leaving = true;
    const code = currentCode;
    try {
        const g = (await get(ref(db, `games/${code}`))).val();
        if (g) {
            const others = Object.keys(g.players || {}).filter(id => id !== me.id);
            if (!others.length) await remove(ref(db, `games/${code}`));
            else {
                const u = { [`players/${me.id}`]: null };
                if (g.host === me.id) u.host = others[0];
                await update(ref(db, `games/${code}`), u);
            }
        }
    } catch (e) { /* ignore */ }
    exitGame();
}
function exitGame(msg) {
    if (unwatch) unwatch(); unwatch = null;
    stopTracking(); destroyMap(); destroyReplay(); destroySpecMap(); clearExtras(); releaseAwake(); closeAllChat();
    spectating = false; viewSpec = false; setStealth(false); stopCompass();
    document.body.removeAttribute("data-role");
    ["req-overlay", "pause-overlay", "stun-overlay"].forEach(id => $(id).classList.add("hidden"));
    currentCode = null; game = null; gameLoaded = false; lastRound = null; lastSig = ""; landing = true; myTrail = [];
    localStorage.removeItem("mh_code");
    if (msg) toast(msg);
    route();
}
async function changeSetting(key, value) {
    if (!game || game.host !== me.id || game.status !== "lobby") return;
    await update(gref(), { [`settings/${key}`]: Number(value) });
}
async function applyMode(m) {
    if (!game || game.host !== me.id || game.status !== "lobby" || !MODES[m]) return;
    const u = { "settings/mode": m };
    Object.entries(MODES[m].defaults).forEach(([k, v]) => { u[`settings/${k}`] = v; });
    await update(gref(), u);
}
async function applyPreset(name) {
    if (!game || game.host !== me.id || game.status !== "lobby") return;
    const u = {}; Object.entries(PRESETS[name]).forEach(([k, v]) => { u[`settings/${k}`] = v; });
    await update(gref(), u);
}
async function kick(id) {
    if (!game || game.host !== me.id || id === me.id) return;
    if (!confirm(`Remove ${game.players[id].name} from the game?`)) return;
    await update(gref(), { [`players/${id}`]: null });
}
async function toggleReady() {
    const mine = game.players[me.id];
    await update(gref(), { [`players/${me.id}/ready`]: !mine.ready });
}
async function setEmoji(e) {
    me.emoji = e; localStorage.setItem("mh_emoji", e); renderProfile();
    if (game && game.players && game.players[me.id]) await update(gref(), { [`players/${me.id}/emoji`]: e || null });
}
async function resetScores() { if (confirm("Reset the series scoreboard?")) await update(gref(), { scores: null, rc: null }); }

async function shareText(title, text, url) {
    if (navigator.share) { try { await navigator.share({ title, text, url }); } catch (e) { /* cancelled */ } }
    else { try { await navigator.clipboard.writeText(`${text}\n${url}`); toast("Copied to your clipboard."); } catch (e) { toast(url); } }
}
const inviteUrl = () => `${location.origin}${location.pathname}?join=${currentCode}`;
const shareInvite = () => shareText("Manhunt", `Join my Manhunt game! Code: ${currentCode}`, inviteUrl());

/* ---------- Starting, pausing, ending ---------- */
async function startGame() {
    if (!game || game.host !== me.id) return;
    const players = plist(game), s = S(), m = curMode();
    if (players.length < CONFIG.MIN_PLAYERS) { $("err-lobby").textContent = `Need at least ${CONFIG.MIN_PLAYERS} players.`; return; }
    if ((s.radius > 0 || m === "ctf") && !lastPos) { $("err-lobby").textContent = "Turn on your location first. The play area and bases are placed where you stand."; return; }
    if (s.base && MODES[m].base && !lastPos) { $("err-lobby").textContent = "Turn on your location first. The safe base is placed where you stand."; return; }
    const noLoc = players.filter(p => !p.loc);
    if (noLoc.length && !confirm(`${noLoc.map(p => p.name).join(", ")} ${noLoc.length > 1 ? "haven't" : "hasn't"} turned on location yet. Start anyway?`)) return;
    const notReady = players.filter(p => !p.ready && p.id !== me.id);
    if (notReady.length && !confirm(`${notReady.map(p => p.name).join(", ")} ${notReady.length > 1 ? "aren't" : "isn't"} ready. Start anyway?`)) return;
    $("err-lobby").textContent = "";
    const ids = players.map(p => p.id), hist = game.rc || {}, assign = assignRoles(m, ids, s, hist), u = {};
    ids.forEach(id => {
        Object.entries(startFields(m, assign[id], s)).forEach(([k, v]) => { u[`players/${id}/${k}`] = v; });
        const k = rcKey(m, assign[id].role); if (k) u[`rc/${id}/${k}`] = ((hist[id] || {})[k] || 0) + 1;
    });
    u.area = s.radius > 0 ? { lat: lastPos.lat, lng: lastPos.lng, r: s.radius } : null;
    u.base = s.base && MODES[m].base ? { lat: lastPos.lat, lng: lastPos.lng, r: CONFIG.BASE_R } : null;
    if (m === "ctf") {
        const o = destination(lastPos.lat, lastPos.lng, rand(0, 360), s.ctfDist);
        u.flags = { red: { lat: lastPos.lat, lng: lastPos.lng }, blue: { lat: o.lat, lng: o.lng } }; u.score = { red: 0, blue: 0 };
    } else { u.flags = null; u.score = null; }
    u.bombAt = m === "bomb" ? now() + (s.hide + rand(60, 150)) * 1000 : null;
    u.twistAt = s.twists ? now() + (s.hide + rand(150, 240)) * 1000 : null;
    u.dropAt = s.drops && m !== "bomb" ? now() + (s.hide + rand(120, 200)) * 1000 : null;
    u.bountyId = s.bounty ? chooseBounty(m, assign, ids) : null;
    Object.assign(u, {
        "chat/hunters": null, "chat/hiders": null, "chat/red": null, "chat/blue": null, sos: null, trails: null, react: null, pins: null, votes: null,
        twist: null, drop: null, pingShift: null, pausedAt: null, endedAt: null, endReason: null, event: null, log: null
    });
    if (u.bountyId) { const id = uid(), name = game.players[u.bountyId].name; u.event = { id, text: `The bounty is on ${name}!` }; u.log = { [id]: { text: `The bounty is on ${name}!`, at: serverTimestamp() } }; }
    u.status = "playing"; u.startedAt = serverTimestamp(); u.round = (game.round || 0) + 1;
    await update(gref(), u);
}
async function resetLobby() {
    if (!game || game.host !== me.id) return;
    const players = plist(game), m = curMode();
    const u = {
        status: "lobby", startedAt: null, pausedAt: null, endReason: null, event: null, log: null, sos: null, area: null, base: null, bombAt: null,
        flags: null, score: null, bountyId: null, twist: null, drop: null, twistAt: null, dropAt: null, pingShift: null, pins: null
    };
    if (game.status === "ended") {   /* add this round's points to the series scoreboard */
        const out = outcome(m, players, game), pts = scoresFor(m, players, out, game, game.endedAt);
        players.forEach(p => {
            const old = (game.scores || {})[p.id] || { pts: 0, games: 0, wins: 0 };
            u[`scores/${p.id}`] = { name: p.name, pts: old.pts + (pts[p.id] || 0), games: old.games + 1, wins: old.wins + (out.winners.has(p.id) ? 1 : 0) };
        });
    }
    const next = tallyVotes(game.votes).winner;   /* the lobby switches to whatever everyone voted for */
    u.votes = null;
    if (next && next !== m) { u["settings/mode"] = next; Object.entries(MODES[next].defaults).forEach(([k, v]) => { u[`settings/${k}`] = v; }); }
    players.forEach(p => { Object.entries(blankFields()).forEach(([k, v]) => { u[`players/${p.id}/${k}`] = v; }); u[`players/${p.id}/ready`] = false; });
    await update(gref(), u);
}
async function togglePause() {
    if (!game || game.host !== me.id || game.status !== "playing") return;
    if (!game.pausedAt) { await update(gref(), evt("The host paused the game.", { pausedAt: serverTimestamp() })); return; }
    const delta = now() - game.pausedAt, u = { pausedAt: null, startedAt: game.startedAt + delta };
    if (game.bombAt > 0) u.bombAt = game.bombAt + delta;
    if (game.twistAt) u.twistAt = game.twistAt + delta;
    if (game.dropAt) u.dropAt = game.dropAt + delta;
    if (game.drop && game.drop.at) u["drop/at"] = game.drop.at + delta;
    await update(gref(), evt("The game is back on.", u));
}
async function endGame() { if (confirm("End the game for everyone?")) await update(gref(), { status: "ended", endReason: "host", endedAt: serverTimestamp() }); }
function finishGame(reason) { update(gref(), { status: "ended", endReason: reason, endedAt: serverTimestamp() }); }

/* ---------- Catching, accusing, passing ---------- */
async function selfCaught() {
    if (!confirm("Tell everyone you were caught?")) return;
    await update(gref(), evt(`${me.name} says they were caught.`, { [`players/${me.id}/caught`]: true, [`players/${me.id}/caughtAt`]: serverTimestamp() }));
}
async function requestOn(id, kind) {
    const p = game.players[id], mine = game.players[me.id];
    if (!p || p.caught || p.catchRequest) return;
    if (kind === "catch" && (p.jailUntil || 0) > now()) { toast("They're in jail right now."); return; }
    if (kind === "catch" && baseBlocks(p)) { toast("They're in the safe base. You can't catch them there."); return; }
    if (kind === "pass" && !mine.bomb) return;
    await update(gref(), { [`players/${id}/catchRequest`]: { by: me.id, byName: mine.name, at: Date.now(), kind } });
    toast(kind === "pass" ? `Passing the bomb to ${p.name}…` : `Asked ${p.name} to confirm.`);
}
async function cancelRequest(id) { await update(gref(), { [`players/${id}/catchRequest`]: null }); }
async function accuse(id) {
    const p = game.players[id], mine = game.players[me.id];
    if (!p || p.caught || mine.accused) return;
    if (!confirm(`Accuse ${p.name} of being the spy? You only get one accusation.`)) return;
    const u = { [`players/${me.id}/accused`]: true };
    if (p.role === "spy") {
        u[`players/${id}/caught`] = true; u[`players/${id}/caughtAt`] = serverTimestamp(); u[`players/${id}/caughtBy`] = me.id;
        await update(gref(), evt(`${mine.name} exposed the spy: ${p.name}. They're out!`, u));
    } else await update(gref(), evt(`${mine.name} made a wrong accusation.`, u));
}
async function revive(id) {
    const p = game.players[id], mine = game.players[me.id];
    if (!p || !p.caught || mine.medicUsed) return;
    if (!confirm(`Revive ${p.name}? You only get one revive.`)) return;
    await update(gref(), evt(`${mine.name} revived ${p.name}!`, {
        [`players/${id}/caught`]: false, [`players/${id}/caughtAt`]: null, [`players/${id}/caughtBy`]: null, [`players/${me.id}/medicUsed`]: true
    }));
}
async function respondRequest(accept) {
    const mine = game.players[me.id], req = mine && mine.catchRequest;
    if (!req) return;
    const m = curMode(), s = S(), by = game.players[req.by], u = { [`players/${me.id}/catchRequest`]: null };
    if (!accept) {
        await update(gref(), evt(req.kind === "pass" ? `${mine.name} refused the bomb.` : `${mine.name} says they weren't caught.`, u)); return;
    }
    const out = text => update(gref(), evt(text, u));
    if (req.kind === "pass") {
        if (!by || !by.bomb) { toast("That pass expired."); await update(gref(), u); return; }
        u[`players/${me.id}/bomb`] = true; u[`players/${req.by}/bomb`] = false;
        return out(`${req.byName} passed the bomb to ${mine.name}!`);
    }
    if (m === "infection") {
        Object.assign(u, {
            [`players/${me.id}/role`]: "hunter", [`players/${me.id}/infected`]: true, [`players/${me.id}/perk`]: null, [`players/${me.id}/scansLeft`]: 1,
            [`players/${me.id}/cloaks`]: 0, [`players/${me.id}/decoys`]: 0, [`players/${me.id}/cloakUntil`]: null, [`players/${me.id}/decoy`]: null,
            [`players/${me.id}/caughtAt`]: serverTimestamp(), [`players/${me.id}/caughtBy`]: req.by
        });
        return out(`${mine.name} was infected by ${req.byName}.`);
    }
    if (m === "sardines") {
        const left = plist(game).filter(p => p.role === "hunter").length - 1;
        Object.assign(u, {
            [`players/${req.by}/role`]: "hider", [`players/${req.by}/finds`]: ((by && by.finds) || 0) + 1, [`players/${req.by}/scansLeft`]: 0,
            [`players/${req.by}/cloaks`]: s.powers ? 1 : 0, [`players/${req.by}/decoys`]: s.powers ? 1 : 0
        });
        return out(`${req.byName} found the sardines! ${left} seeker${left === 1 ? "" : "s"} left.`);
    }
    if (m === "assassin") {
        Object.assign(u, {
            [`players/${me.id}/caught`]: true, [`players/${me.id}/caughtAt`]: serverTimestamp(), [`players/${me.id}/caughtBy`]: req.by,
            [`players/${req.by}/target`]: mine.target, [`players/${req.by}/kills`]: ((by && by.kills) || 0) + 1
        });
        return out(`${mine.name} was taken out by ${req.byName}.`);
    }
    if (m === "ctf") {
        const en = mine.role === "red" ? "blue" : "red", carrying = game.flags && game.flags[en] && game.flags[en].carrier === me.id;
        Object.assign(u, { [`players/${me.id}/jailUntil`]: now() + CONFIG.JAIL_S * 1000, [`players/${req.by}/tags`]: ((by && by.tags) || 0) + 1 });
        if (carrying) u[`flags/${en}/carrier`] = null;
        return out(`${mine.name} was tagged by ${req.byName}${carrying ? " and dropped the flag!" : "."}`);
    }
    Object.assign(u, { [`players/${me.id}/caught`]: true, [`players/${me.id}/caughtAt`]: serverTimestamp(), [`players/${me.id}/caughtBy`]: req.by });
    return out(`${mine.name} was caught by ${req.byName}.`);
}

/* ---------- Powers ---------- */
async function useCloak() {
    const mine = game.players[me.id];
    if (!mine.cloaks) return;
    await update(gref(), { [`players/${me.id}/cloaks`]: mine.cloaks - 1, [`players/${me.id}/cloakUntil`]: now() + 100000 });
    toast("Cloaked. Hunters can't see you for the next 100 seconds.");
}
async function useDecoy() {
    const mine = game.players[me.id];
    if (!mine.decoys || !lastPos) return;
    const d = destination(lastPos.lat, lastPos.lng, rand(0, 360), rand(90, 160));
    await update(gref(), { [`players/${me.id}/decoys`]: mine.decoys - 1, [`players/${me.id}/decoy`]: { lat: d.lat, lng: d.lng, until: now() + S().ping * 2000 + 5000 } });
    toast("Decoy placed. Hunters will see a fake you at the next ping.");
}
async function setTrap() {
    const mine = game.players[me.id];
    if (!mine.traps || !lastPos) return;
    await update(gref(), { [`players/${me.id}/traps`]: 0, [`players/${me.id}/trap`]: { lat: lastPos.lat, lng: lastPos.lng, used: false } });
    toast("Trap set here. The first hunter to walk into it is stunned.");
}
function useScan() {
    const mine = game.players[me.id];
    if (!mine.scansLeft || now() < (mine.scanReadyAt || 0)) { toast("Scan isn't ready yet."); return; }
    takeSnapshot(plist(game), mine, elapsedNow() - S().hide);
    radarSig = ""; drawPings(); overlaySig = "";
    update(gref(), evt("A hunter used a scan!", { [`players/${me.id}/scansLeft`]: mine.scansLeft - 1, [`players/${me.id}/scanReadyAt`]: now() + scanCooldown(mine) * 1000 }));
    toast("Scan complete."); buzz(150);
}

/* ---------- SOS ---------- */
async function sendSos() {
    if (!confirm("Send an SOS? Everyone in the game will see your exact location. In a real emergency, call your local emergency number.")) return;
    await update(gref(), evt(`${me.name} needs help!`, { [`sos/${me.id}`]: { name: me.name, lat: lastPos ? lastPos.lat : null, lng: lastPos ? lastPos.lng : null, at: serverTimestamp() } }));
}
async function dismissSos(id) { await update(gref(), { [`sos/${id}`]: null }); }
function renderSos() {
    const list = Object.entries(game.sos || {});
    $("sos-list").innerHTML = list.map(([id, s]) => {
        const where = s.lat != null ? `<a href="https://www.google.com/maps?q=${s.lat},${s.lng}" target="_blank" rel="noopener">Open in Maps</a>` + (lastPos ? ` · ${fmtDist(dist(lastPos, s))} ${compass(bearing(lastPos, s))} of you` : "") : "Location unavailable";
        const can = id === me.id || game.host === me.id;
        return `<li><b>SOS: ${esc(s.name)} needs help</b><span>${where}</span>${can ? `<button class="mini" data-sos="${id}" type="button">${id === me.id ? "I'm okay now" : "Dismiss"}</button>` : ""}</li>`;
    }).join("");
    list.forEach(([id]) => { if (!sosSeen.has(id)) { sosSeen.add(id); if (id !== me.id) { buzz([300, 100, 300, 100, 300]); beep([440, 880, 440]); notify("SOS", `${game.sos[id].name} needs help!`); } } });
    sosSeen.forEach(id => { if (!(game.sos || {})[id]) sosSeen.delete(id); });
}

/* ---------- Location ---------- */
let watchId = null, lastPos = null, centered = false, locState = "unknown";
const LOC_MSGS = {
    unknown: "Turn on location so the game can work.",
    insecure: "Location only works on a secure (https) link. Open your GitHub Pages link instead of a local network address.",
    denied: "Location is blocked. In your browser, tap the lock icon by the address bar, set Location to Allow, then reload. On iPhone also check Settings > Privacy > Location Services.",
    unavailable: "Couldn't get your location. Make sure location is on in your phone settings."
};
function setLoc(state) {
    locState = state;
    document.querySelectorAll(".loc-bar").forEach(el => {
        el.classList.toggle("hidden", state === "ok");
        el.querySelector(".loc-msg").textContent = LOC_MSGS[state] || LOC_MSGS.unknown;
        el.querySelector("button").classList.toggle("hidden", state === "insecure");
    });
}
function onPos(pos) {
    lastPos = { lat: pos.coords.latitude, lng: pos.coords.longitude };
    if (locState !== "ok") setLoc("ok");
    placeMe();
    if (map && !centered) { map.jumpTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); centered = true; }
    const mine = game && game.players && game.players[me.id];
    if (mine && !mine.loc && currentCode) update(ref(db, `games/${currentCode}/players/${me.id}`), { loc: true });
    checkBounds();
}
function onPosErr(e) { if (e.code === 1) setLoc("denied"); else if (!lastPos) setLoc("unavailable"); }
function startTracking() {
    if (watchId !== null) return;
    if (!window.isSecureContext) { setLoc("insecure"); return; }
    if (!navigator.geolocation) { setLoc("unavailable"); return; }
    watchId = navigator.geolocation.watchPosition(onPos, onPosErr, { enableHighAccuracy: true, maximumAge: 2000, timeout: 20000 });
}
function enableLocation() {
    if (!window.isSecureContext) { setLoc("insecure"); return; }
    if (!navigator.geolocation) { setLoc("unavailable"); return; }
    navigator.geolocation.getCurrentPosition(onPos, onPosErr, { enableHighAccuracy: true, timeout: 20000 });
    startTracking();
}
function stopTracking() { if (watchId !== null) navigator.geolocation.clearWatch(watchId); watchId = null; centered = false; }

/* the play area, shrinking over time if the host chose that */
function areaNow() {
    const a = game && game.area; if (!a) return null;
    const s = S(); let r = a.r;
    if (s.shrink && game.status === "playing" && game.startedAt) {
        const fin = s.shrink === 1 ? 0.5 : 0.25, T = s.shrink === 1 ? 1800 : 900;
        r = a.r * (1 - (1 - fin) * Math.min(1, Math.max(0, elapsedNow() - s.hide) / T));
    }
    return { lat: a.lat, lng: a.lng, r };
}
function checkBounds() {
    const a = game && game.status === "playing" && areaNow();
    if (!a || !lastPos) { $("bounds-warn").classList.add("hidden"); return; }
    const out = dist(lastPos, a) > a.r;
    $("bounds-warn").classList.toggle("hidden", !out);
    if (out && !boundsWarned) { boundsWarned = true; toast("You left the play area."); buzz(300); beep([440, 330]); }
    if (!out) boundsWarned = false;
}
const baseBlocks = p => !!(game.base && p.lat != null && (p.baseUsed || 0) < CONFIG.BASE_BUDGET && dist(p, game.base) <= game.base.r);

/* every 5 seconds: record my trail for the replay and share my position if my role does */
function pushLocation() {
    if (!game || game.status !== "playing" || game.pausedAt || !lastPos) return;
    const mine = game.players[me.id]; if (!mine) return;
    myTrail.push([Math.round(elapsedNow()), +lastPos.lat.toFixed(5), +lastPos.lng.toFixed(5)]);
    if (myTrail.length > 900) myTrail.shift();
    if (!sharesLocation(curMode(), mine)) return;
    const u = { lat: lastPos.lat, lng: lastPos.lng, ts: Date.now() };
    if (game.base && mine.role !== "hunter" && (mine.baseUsed || 0) < CONFIG.BASE_BUDGET && dist(lastPos, game.base) <= game.base.r) u.baseUsed = (mine.baseUsed || 0) + 5;
    update(ref(db, `games/${currentCode}/players/${me.id}`), u);
}
setInterval(pushLocation, 5000);

/* keep the screen on during a game */
let wakeLock = null;
async function keepAwake() {
    try { if ("wakeLock" in navigator && !wakeLock) { wakeLock = await navigator.wakeLock.request("screen"); wakeLock.addEventListener("release", () => { wakeLock = null; }); } } catch (e) { }
}
function releaseAwake() { try { if (wakeLock) wakeLock.release(); } catch (e) { } wakeLock = null; }
document.addEventListener("visibilitychange", () => { if (document.visibilityState === "visible" && game && game.status === "playing") keepAwake(); });

/* ---------- Map ---------- */
let map = null, myMarker = null, missionMarker = null, pingMarkers = [], lastPing = -1, pingSnapshot = [], pingHist = {}, lastPingPos = {};
let styleKey = localStorage.getItem("mh_style") || "street";
if (!STYLES[styleKey]) styleKey = "street";
const GEO = {
    area: [{ id: "area-fill", type: "fill", paint: { "fill-color": "#f2b134", "fill-opacity": 0.06 } }, { id: "area-line", type: "line", paint: { "line-color": "#f2b134", "line-width": 3, "line-dasharray": [2, 2] } }],
    base: [{ id: "base-fill", type: "fill", paint: { "fill-color": "#4fd18b", "fill-opacity": 0.28 } }, { id: "base-line", type: "line", paint: { "line-color": "#4fd18b", "line-width": 2 } }],
    flagred: [{ id: "flagred-fill", type: "fill", paint: { "fill-color": "#ff6b57", "fill-opacity": 0.25 } }, { id: "flagred-line", type: "line", paint: { "line-color": "#ff6b57", "line-width": 2 } }],
    flagblue: [{ id: "flagblue-fill", type: "fill", paint: { "fill-color": "#4aa3ff", "fill-opacity": 0.25 } }, { id: "flagblue-line", type: "line", paint: { "line-color": "#4aa3ff", "line-width": 2 } }],
    fuzz: [{ id: "fuzz-fill", type: "fill", paint: { "fill-color": "#ff6b57", "fill-opacity": 0.16 } }, { id: "fuzz-line", type: "line", paint: { "line-color": "#ff6b57", "line-width": 1.5 } }]
};
function geoSet(name, features) {
    if (!map.getSource(name)) {
        map.addSource(name, { type: "geojson", data: { type: "FeatureCollection", features: [] } });
        GEO[name].forEach(l => map.addLayer({ ...l, source: name }));
    }
    map.getSource(name).setData({ type: "FeatureCollection", features });
}
function drawOverlays() {
    if (!map || !game) return;
    try {
        const a = areaNow();
        geoSet("area", a ? [circle(a.lat, a.lng, a.r)] : []);
        geoSet("base", game.base ? [circle(game.base.lat, game.base.lng, game.base.r)] : []);
        geoSet("flagred", game.flags ? [circle(game.flags.red.lat, game.flags.red.lng, CONFIG.FLAG_R)] : []);
        geoSet("flagblue", game.flags ? [circle(game.flags.blue.lat, game.flags.blue.lng, CONFIG.FLAG_R)] : []);
        geoSet("fuzz", pingSnapshot.filter(p => p.fr > 5).map(p => circle(p.lat, p.lng, p.fr)));
    } catch (e) { /* style still loading; style.load will redraw */ }
}
function ensureMap() {
    if (map) return;
    try {
        map = new maplibregl.Map({ container: "map", style: STYLES[styleKey].style, center: [0, 20], zoom: 2 });
        map.addControl(new maplibregl.NavigationControl({ showCompass: true }), "top-right");
        map.on("style.load", drawOverlays);
        map.on("click", e => { if (pinMode && game && game.status === "playing") placePin(e.lngLat.lat, e.lngLat.lng); });
        $("map").classList.remove("hidden"); $("map-fallback").classList.add("hidden");
        placeMe();
        if (lastPos) { map.jumpTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); centered = true; }
    } catch (e) {
        map = null; $("map").classList.add("hidden");
        $("map-fallback").classList.remove("hidden");
        $("map-fallback").textContent = "The map couldn't load (your browser may not support WebGL).";
    }
}
function cycleStyle() {
    const keys = Object.keys(STYLES); styleKey = keys[(keys.indexOf(styleKey) + 1) % keys.length];
    localStorage.setItem("mh_style", styleKey); renderStyleBtn();
    if (map) { try { map.setStyle(STYLES[styleKey].style); } catch (e) { } }
}
const renderStyleBtn = () => { $("btn-style").textContent = "Map: " + STYLES[styleKey].label; };
function destroyMap() {
    clearExtras();
    pingMarkers.forEach(m => m.remove()); pingMarkers = [];
    if (myMarker) myMarker.remove(); myMarker = null;
    if (missionMarker) missionMarker.remove(); missionMarker = null;
    if (map) map.remove(); map = null; centered = false; overlaySig = "";
}
function placeMe() {
    if (!map || !lastPos) return;
    if (!myMarker) { const el = document.createElement("div"); el.className = "dot me"; myMarker = new maplibregl.Marker({ element: el }); }
    myMarker.setLngLat([lastPos.lng, lastPos.lat]).addTo(map);
}
function dotEl(cls, p, opacity) {
    const el = document.createElement("div"); el.className = "dot " + cls; el.style.background = color(p.name);
    if (cls === "ping") { el.textContent = markerFace(p.name, p.emoji); el.title = p.name; }
    if (opacity) el.style.opacity = String(opacity);
    return el;
}
function drawPings() {
    pingMarkers.forEach(m => m.remove()); pingMarkers = [];
    if (!map) return;
    pingSnapshot.forEach(p => (pingHist[p.key] || []).forEach((pt, i) =>
        pingMarkers.push(new maplibregl.Marker({ element: dotEl("trail", p, 0.25 + 0.15 * i) }).setLngLat([pt.lng, pt.lat]).addTo(map))));
    pingSnapshot.forEach(p => pingMarkers.push(new maplibregl.Marker({ element: dotEl("ping", p) }).setLngLat([p.lng, p.lat]).addTo(map)));
    drawOverlays();
}
function recordPing(snapshot) {
    snapshot.forEach(p => {
        if (lastPingPos[p.key]) pingHist[p.key] = (pingHist[p.key] || []).concat([lastPingPos[p.key]]).slice(-3);
        lastPingPos[p.key] = { lat: p.lat, lng: p.lng };
    });
}
/* what a ping reveals: positions of the players this viewer is allowed to see, minus cloaked ones, plus decoys */
function takeSnapshot(players, mine, sinceHunt) {
    const m = curMode(), s = S(), t = now(), out = [];
    const r = s.fuzzy ? fuzzRadius(Math.max(0, sinceHunt)) : 0;
    const add = (p, lat, lng, key) => {
        let la = lat, ln = lng, fr = 0;
        if (r > 5) { fr = r; const d = destination(lat, lng, rand(0, 360), Math.sqrt(Math.random()) * r * 0.9); la = d.lat; ln = d.lng; }
        out.push({ id: p.id, key, name: p.name, emoji: p.emoji, lat: la, lng: ln, fr });
    };
    pingTargets(m, mine, players, game.bountyId).forEach(p => {
        if (p.lat == null || (p.cloakUntil && p.cloakUntil > t)) return;
        add(p, p.lat, p.lng, p.id);
        if (p.decoy && p.decoy.until > t) add(p, p.decoy.lat, p.decoy.lng, p.id + "d");
    });
    pingSnapshot = out; recordPing(out);
}

/* ---------- Radar ---------- */
if (reducedMotion) { const sw = $("radar-sweep"); if (sw) sw.remove(); }
function updateRadar(show) {
    $("radar-wrap").classList.toggle("hidden", !show);
    if (!show) return;
    const sig = (lastPos ? lastPos.lat.toFixed(5) + lastPos.lng.toFixed(5) : "") + "|" + pingSnapshot.map(p => p.key + p.lat + p.lng).join();
    if (sig === radarSig) return;
    radarSig = sig;
    if (!lastPos || !pingSnapshot.length) {
        $("radar-dots").innerHTML = "";
        $("radar-scale").textContent = lastPos ? "Players show up here after each ping." : "Turn on location to use the radar.";
        return;
    }
    const ds = pingSnapshot.map(p => ({ p, d: dist(lastPos, p), b: bearing(lastPos, p) }));
    const far = Math.max(...ds.map(x => x.d));
    const range = [50, 100, 200, 300, 500, 1000, 2000, 5000, 20000].find(r => r >= far * 1.1) || far * 1.1;
    $("radar-dots").innerHTML = ds.map(x => {
        const r = Math.min(x.d / range, 1) * 99, a = x.b * Math.PI / 180;
        const cx = (r * Math.sin(a)).toFixed(1), cy = (-r * Math.cos(a)).toFixed(1);
        return `<g><circle cx="${cx}" cy="${cy}" r="7.5" fill="${color(x.p.name)}" stroke="#fff" stroke-width="1.5"/><text x="${cx}" y="${(+cy + 2.8).toFixed(1)}" text-anchor="middle" font-size="8" font-weight="700" fill="#101c26">${esc(markerFace(x.p.name, x.p.emoji))}</text></g>`;
    }).join("");
    $("radar-scale").textContent = `Each ring is ${fmtDist(range / 3)}. North is up.`;
}

/* ---------- Replay ---------- */
let replay = null;
function uploadTrail() {
    if (trailRound === game.round) return;
    trailRound = game.round;
    if (myTrail.length < 2) return;
    const step = Math.ceil(myTrail.length / 60);
    const pts = myTrail.filter((_, i) => i % step === 0 || i === myTrail.length - 1);
    update(gref(), { [`trails/${me.id}`]: { name: me.name, p: pts, d: trailDistance(myTrail) } });
}
function posAt(pts, t) {
    if (t <= pts[0][0]) return pts[0];
    for (let i = 1; i < pts.length; i++) {
        if (pts[i][0] >= t) { const a = pts[i - 1], b = pts[i], f = (t - a[0]) / ((b[0] - a[0]) || 1); return [t, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f]; }
    }
    return pts[pts.length - 1];
}

const REPLAY_RESULTS = { map: "replay-map", wrap: "replay-wrap", time: "replay-time", play: "btn-replay-play" };
const REPLAY_HISTORY = { map: "hist-replay-map", wrap: "hist-replay-wrap", time: "hist-time", play: "btn-hist-play" };
function gameTracks() { return Object.entries(game.trails || {}).map(([id, t]) => ({ id, name: t.name, emoji: (game.players[id] || {}).emoji, pts: t.p || [] })); }
function startReplay(tracks, ids = REPLAY_RESULTS) {
    destroyReplay();
    tracks = (tracks || gameTracks()).filter(t => t.pts && t.pts.length > 1);
    if (!tracks.length) { toast("No replay data for this game."); return; }
    $(ids.wrap).classList.remove("hidden"); $(ids.play).textContent = "Pause";
    const all = tracks.flatMap(t => t.pts), dur = Math.max(...all.map(p => p[0]), 1);
    const lats = all.map(p => p[1]), lngs = all.map(p => p[2]);
    try {
        const rm = new maplibregl.Map({ container: ids.map, style: STYLES[styleKey].style, bounds: [[Math.min(...lngs), Math.min(...lats)], [Math.max(...lngs), Math.max(...lats)]], fitBoundsOptions: { padding: 40, maxZoom: 18 } });
        replay = { map: rm, raf: 0, t: 0, dur, paused: false, ids, tracks, markers: tracks.map(t => { const el = dotEl("ping replay", t); el.textContent = markerFace(t.name, t.emoji); return new maplibregl.Marker({ element: el }); }) };
    } catch (e) { toast("The replay map couldn't load."); return; }
    const rate = Math.max(dur / 35, 6);
    let last = performance.now(), loaded = false;
    replay.map.on("load", () => {
        loaded = true;
        replay.map.addSource("trails", { type: "geojson", data: { type: "FeatureCollection", features: [] } });
        replay.map.addLayer({ id: "trails-line", type: "line", source: "trails", paint: { "line-color": ["get", "c"], "line-width": 3, "line-opacity": 0.8 } });
    });
    const frame = now_ => {
        if (!replay) return;
        const dt = (now_ - last) / 1000; last = now_;
        if (!replay.paused) { replay.t += dt * rate; if (replay.t > replay.dur + 2) replay.t = 0; }
        const t = Math.min(replay.t, replay.dur), feats = [];
        replay.tracks.forEach((tr, i) => {
            const cur = posAt(tr.pts, t), line = tr.pts.filter(p => p[0] <= t).map(p => [p[2], p[1]]).concat([[cur[2], cur[1]]]);
            replay.markers[i].setLngLat([cur[2], cur[1]]).addTo(replay.map);
            if (line.length > 1) feats.push({ type: "Feature", properties: { c: color(tr.name) }, geometry: { type: "LineString", coordinates: line } });
        });
        if (loaded && replay.map.getSource("trails")) replay.map.getSource("trails").setData({ type: "FeatureCollection", features: feats });
        $(replay.ids.time).textContent = `${fmt(t)} / ${fmt(replay.dur)}`;
        replay.raf = requestAnimationFrame(frame);
    };
    replay.raf = requestAnimationFrame(frame);
}
function toggleReplayPause(btnId) { if (!replay) return; replay.paused = !replay.paused; $(btnId).textContent = replay.paused ? "Play" : "Pause"; }
function destroyReplay() {
    if (replay) { cancelAnimationFrame(replay.raf); replay.markers.forEach(m => m.remove()); try { replay.map.remove(); } catch (e) { } replay = null; }
    $("replay-wrap").classList.add("hidden"); $("hist-replay-wrap").classList.add("hidden");
}

/* ---------- Small DOM helper: only touch the DOM when the html really changed ---------- */
function setHtml(el, html) { if (el._h !== html) { el._h = html; el.innerHTML = html; } }

/* ---------- Chat and reactions ---------- */
const chatSubs = {}, chatData = {}, lastRead = {};
let chatOpen = false, chatTab = "all", lastSent = 0, pickerFor = null;
function syncChat(mine) {
    const want = channelsFor(curMode(), mine, game.status);
    Object.keys(chatSubs).forEach(ch => { if (!want.includes(ch)) { chatSubs[ch](); delete chatSubs[ch]; delete chatData[ch]; delete lastRead[ch]; } });
    want.forEach(ch => {
        if (chatSubs[ch]) return;
        chatSubs[ch] = onValue(query(ref(db, `games/${currentCode}/chat/${ch}`), limitToLast(50)), snap => {
            const arr = []; snap.forEach(c => { arr.push({ key: c.key, ...c.val() }); });
            const before = (chatData[ch] || []).length;
            chatData[ch] = arr;
            if (lastRead[ch] === undefined) lastRead[ch] = arr.length ? Math.max(...arr.map(m => m.at || 0)) : 0;
            else if (arr.length > before && arr[arr.length - 1].uid !== me.id && !(chatOpen && ch === chatTab)) { beep([660], 0.1); notify("New message", `${arr[arr.length - 1].name}: ${arr[arr.length - 1].text}`); }
            if (chatOpen && ch === chatTab) markRead(ch);
            renderChat(); renderChatBadge();
        });
    });
    if (!want.includes(chatTab)) chatTab = "all";
}
function closeAllChat() {
    Object.keys(chatSubs).forEach(ch => { chatSubs[ch](); delete chatSubs[ch]; });
    Object.keys(chatData).forEach(k => delete chatData[k]); Object.keys(lastRead).forEach(k => delete lastRead[k]);
    chatOpen = false; chatTab = "all"; $("chat").classList.add("hidden");
}
const unread = ch => (chatData[ch] || []).filter(m => m.uid !== me.id && (m.at || 0) > (lastRead[ch] || 0)).length;
function markRead(ch) { const a = chatData[ch] || []; if (a.length) lastRead[ch] = Math.max(...a.map(m => m.at || 0)); }
function renderChatBadge() {
    const total = Object.keys(chatSubs).reduce((n, ch) => n + (chatOpen && ch === chatTab ? 0 : unread(ch)), 0);
    const b = $("chat-badge"); b.textContent = total; b.classList.toggle("hidden", !total);
}
function reactBar(id) {
    const r = (game && game.react && game.react[id]) || {};
    const chips = Object.entries(r).map(([e, users]) => {
        const n = Object.keys(users || {}).length; if (!n) return "";
        return `<button class="react${users[me.id] ? " on" : ""}" data-rk="${id}" data-re="${e}" type="button">${e} ${n}</button>`;
    }).join("");
    const picker = pickerFor === id ? REACTS.map(e => `<button class="react" data-rk="${id}" data-re="${e}" type="button">${e}</button>`).join("") : `<button class="react add" data-rp="${id}" type="button">+</button>`;
    return `<div class="reacts">${chips}${picker}</div>`;
}
async function toggleReact(id, emoji) {
    pickerFor = null;
    const on = !!(((game.react || {})[id] || {})[emoji] || {})[me.id];
    await update(gref(), { [`react/${id}/${emoji}/${me.id}`]: on ? null : true });
    renderChat(); renderFeed();
}
function renderChat() {
    if (!chatOpen) return;
    setHtml($("chat-tabs"), Object.keys(chatSubs).map(ch =>
        `<button class="mini tab${ch === chatTab ? " active" : ""}" data-ch="${ch}" type="button">${CHAT_NAMES[ch]}${ch !== chatTab && unread(ch) ? '<span class="dot-n"></span>' : ""}</button>`).join(""));
    const log = $("chat-log"), near = log.scrollHeight - log.scrollTop - log.clientHeight < 80;
    const msgs = chatData[chatTab] || [];
    setHtml(log, msgs.length
        ? msgs.map(m => `<div class="msg${m.uid === me.id ? " mine" : ""}"><span class="who">${avatarHtml(m.name, (game && game.players[m.uid] || {}).emoji)}${esc(m.name)}</span>${esc(m.text)}${reactBar(m.key)}</div>`).join("")
        : `<div class="empty-chat">No messages yet.</div>`);
    if (near) log.scrollTop = log.scrollHeight;
    setHtml($("chat-chips"), (CHIPS[chatTab] || []).map(t => `<button class="mini chip" data-chip="${esc(t)}" type="button">${esc(t)}</button>`).join(""));
}
function openChat() { chatOpen = true; markRead(chatTab); $("chat").classList.remove("hidden"); renderChat(); renderChatBadge(); $("chat-log").scrollTop = $("chat-log").scrollHeight; }
function closeChat() { chatOpen = false; $("chat").classList.add("hidden"); renderChatBadge(); }
function sendText(text) {
    text = text.trim();
    if (!text || !currentCode || Date.now() - lastSent < 700) return;
    lastSent = Date.now();
    push(ref(db, `games/${currentCode}/chat/${chatTab}`), { uid: me.id, name: me.name, text: text.slice(0, 200), at: serverTimestamp() });
}
function sendChat() { const t = $("chat-input").value; $("chat-input").value = ""; sendText(t); }

/* ---------- Profile and lifetime stats ---------- */
const loadStats = () => { try { return JSON.parse(localStorage.getItem("mh_stats")) || {}; } catch (e) { return {}; } };
const loadBadges = () => { try { return JSON.parse(localStorage.getItem("mh_badges")) || {}; } catch (e) { return {}; } };
function recordStats(out, players) {
    const key = currentCode + "-" + game.round;
    if (statsRound === key) return;
    statsRound = key;
    const mine = players.find(p => p.id === me.id); if (!mine) return;
    const st = Object.assign({ games: 0, wins: 0, catches: 0, best: 0, km: 0 }, loadStats());
    const m = curMode(), meters = trailDistance(myTrail);
    st.games++; if (out.winners.has(me.id)) st.wins++;
    st.catches += players.filter(p => p.caughtBy === me.id).length; st.km += meters / 1000;
    const secs = ((mine.caught && mine.caughtAt ? mine.caughtAt : (game.endedAt || now())) - game.startedAt) / 1000;
    if ((mine.role !== "hunter" || mine.infected) && secs > st.best) st.best = Math.round(secs);
    localStorage.setItem("mh_stats", JSON.stringify(st));
    const owned = loadBadges(), got = evalBadges({ mode: m, mine, players, out, secs, meters, stats: st, game });
    endBadgeIds = got.filter(id => !owned[id]);
    got.forEach(id => { if (!owned[id]) owned[id] = Date.now(); });
    localStorage.setItem("mh_badges", JSON.stringify(owned));
    if (endBadgeIds.length) toast(`New badge: ${BADGES[endBadgeIds[0]].name}!`);
}
function renderProfile() {
    setHtml($("emoji-grid"), [""].concat(EMOJIS).map(e => `<button class="emoji-btn${me.emoji === e ? " on" : ""}" data-emoji="${e}" type="button">${e || "Aa"}</button>`).join(""));
    const st = Object.assign({ games: 0, wins: 0, catches: 0, best: 0, km: 0 }, loadStats()), owned = loadBadges();
    setHtml($("stats-list"), [["Games played", st.games], ["Wins", st.wins], ["Catches", st.catches], ["Longest survival", st.best ? fmt(st.best) : "none yet"], ["Distance walked", st.km ? st.km.toFixed(1) + " km" : "none yet"]]
        .map(([k, v]) => `<li><span>${k}</span><span class="tag">${v}</span></li>`).join(""));
    setHtml($("badge-list"), Object.entries(BADGES).map(([id, b]) => `<li class="${owned[id] ? "" : "badge-locked"}"><span><b>${esc(b.name)}</b><br><span class="tag">${esc(b.desc)}</span></span><span class="tag">${owned[id] ? "Earned" : "Locked"}</span></li>`).join(""));
}

/* ---------- Rules text ---------- */
function buildRules() {
    const s = S(), m = modeOf(s);
    $("rules-title").textContent = "How it works: " + MODES[m].name;
    setHtml($("rules-list"), rulesFor(m, s).map(t => `<li>${esc(t)}</li>`).join(""));
}

/* ---------- Per-tick game logic ---------- */
async function resolveBomb() {
    const expected = game.bombAt;
    const res = await runTransaction(ref(db, `games/${currentCode}/bombAt`), cur => cur === expected ? -1 : undefined);
    if (!res.committed) return;
    const players = plist(game), holder = players.find(p => p.bomb && !p.caught), u = {};
    if (holder) { u[`players/${holder.id}/caught`] = true; u[`players/${holder.id}/caughtAt`] = serverTimestamp(); u[`players/${holder.id}/bomb`] = false; u[`players/${holder.id}/catchRequest`] = null; }
    const alive = players.filter(p => !p.caught && (!holder || p.id !== holder.id));
    if (alive.length > 1) { const next = alive[Math.floor(Math.random() * alive.length)]; u[`players/${next.id}/bomb`] = true; u.bombAt = now() + rand(60, 150) * 1000; }
    else u.bombAt = 0;
    await update(gref(), evt(holder ? `${holder.name} blew up!` : "The bomb fizzled out.", u));
}
function tickBomb(mine) {
    if (curMode() !== "bomb" || game.pausedAt) return;
    if (game.bombAt > 0 && now() >= game.bombAt && !bombBusy) { bombBusy = true; resolveBomb().catch(() => { }).finally(() => { bombBusy = false; }); }
    if (mine.bomb && !mine.caught && game.bombAt > 0) {   /* the holder's phone ticks faster as the fuse runs out */
        const left = game.bombAt - now();
        if (left < 20000 && now() >= nextTickAt) { nextTickAt = now() + Math.max(250, left / 16); beep([1200], 0.04); buzz(40); }
    }
}
function tickTraps(players, mine) {
    if (mine.role !== "hunter" || !lastPos || game.pausedAt) return;
    players.forEach(p => {
        if (p.trap && !p.trap.used && !trapHandled.has(p.id) && dist(lastPos, p.trap) < CONFIG.TRAP_R) {
            trapHandled.add(p.id);
            update(gref(), evt("A hunter walked into a trap!", { [`players/${p.id}/trap/used`]: true, [`players/${me.id}/stunUntil`]: now() + 30000 }));
        }
    });
}
function tickMission(mine, elapsed) {
    const s = S(), m = curMode(), st = $("mission-status");
    const eligible = s.missions && (m === "classic" || m === "infection" || m === "sardines") && mine.role !== "hunter" && !mine.caught && elapsed >= s.hide && lastPos && !game.pausedAt;
    if (!eligible) { st.classList.add("hidden"); syncMissionMarker(null); return; }
    const mi = mine.mission, mref = ref(db, `games/${currentCode}/players/${me.id}`);
    if (mi && now() - mi.at > 240000) { update(mref, { mission: null, nextMissionAt: now() + 60000 }); return; }
    if (!mi) {
        st.classList.add("hidden"); syncMissionMarker(null);
        if (now() >= (mine.nextMissionAt || 0) && !issuingMission) {
            issuingMission = true;
            let tgt = null; const a = areaNow();
            for (let i = 0; i < 8 && !tgt; i++) { const c = destination(lastPos.lat, lastPos.lng, rand(0, 360), rand(120, 220)); if (!a || dist(c, a) < a.r * 0.9) tgt = c; }
            update(mref, tgt ? { mission: { lat: tgt.lat, lng: tgt.lng, at: now() } } : { nextMissionAt: now() + 30000 }).finally(() => { issuingMission = false; });
        }
        return;
    }
    const d = dist(lastPos, mi);
    if (d < CONFIG.MISSION_R && !missionDone) {
        missionDone = true;
        update(mref, { mission: null, nextMissionAt: now() + 90000, cloaks: (mine.cloaks || 0) + 1 }).finally(() => { missionDone = false; });
        toast("Mission complete! You earned a free cloak."); buzz(200); beep([880, 1320]);
        return;
    }
    st.classList.remove("hidden");
    st.textContent = `Mission: reach the gold marker, ${fmtDist(d)} ${compass(bearing(lastPos, mi))}. ${fmt(240 - (now() - mi.at) / 1000)} left. Reward: a free cloak.`;
    syncMissionMarker(mi);
}
function syncMissionMarker(mi) {
    if (!map || !mi) { if (missionMarker) { missionMarker.remove(); missionMarker = null; } return; }
    if (!missionMarker) { const el = document.createElement("div"); el.className = "dot mission"; missionMarker = new maplibregl.Marker({ element: el }); }
    missionMarker.setLngLat([mi.lng, mi.lat]).addTo(map);
}
function dangerSources(m, mine, players, t) {
    if (mine.caught) return [];
    if (m === "classic" || m === "infection" || m === "sardines") return mine.role !== "hunter" ? players.filter(p => p.role === "hunter") : [];
    if (m === "assassin") return players.filter(p => !p.caught && p.target === me.id);
    if (m === "ctf") return players.filter(p => p.role !== mine.role && !((p.jailUntil || 0) > t));
    return [];
}
function tickDanger(players, mine, s) {
    const w = $("danger-warn"), m = curMode(), t = now();
    let msg = "";
    if (s.alert && lastPos && !game.pausedAt) {
        const srcs = dangerSources(m, mine, players, t).filter(p => p.lat != null && !(p.cloakUntil && p.cloakUntil > t));
        if (srcs.length) {
            const d = Math.min(...srcs.map(p => dist(lastPos, p))), r = m === "assassin" ? 80 : 60;
            if (d < r) {
                msg = d < 25 ? "Your heart is racing! Someone is right next to you." : `Your heart pounds. Danger within ${r} m.`;
                if (t >= nextHeartAt) { nextHeartAt = t + (d < 25 ? 4000 : 8000); buzz(d < 25 ? [120, 80, 120, 80, 120] : [90, 70, 90]); beep([110, 90], 0.12); }
            }
        }
    }
    dangerMsg = msg; w.textContent = msg; w.classList.toggle("hidden", !msg);
}
function renderPowers(mine, elapsed) {
    const m = curMode(), s = S(), t = now(), alive = !mine.caught;
    const show = (id, on, text, dis) => { const b = $(id); b.classList.toggle("hidden", !on); if (on) { b.textContent = text; b.disabled = !!dis; } };
    const pw = s.powers && hasPowers(m, mine);
    const cloaked = mine.cloakUntil && mine.cloakUntil > t, decoyed = mine.decoy && mine.decoy.until > t;
    show("btn-cloak", pw && (mine.cloaks > 0 || cloaked), cloaked ? "Cloaked" : `Cloak (${mine.cloaks})`, cloaked);
    show("btn-decoy", pw && (mine.decoys > 0 || decoyed), decoyed ? "Decoy active" : `Decoy (${mine.decoys})`, decoyed);
    show("btn-trap", m === "classic" && alive && (mine.perk === "trapper" || mine.traps > 0 || mine.trap), mine.trap ? "Trap set" : `Set trap here (${mine.traps || 0})`, !mine.traps);
    const wait = Math.ceil(((mine.scanReadyAt || 0) - t) / 1000);
    show("btn-scan", mine.role === "hunter" && alive && elapsed >= s.hide && (m === "classic" || m === "infection" || m === "sardines"), mine.scansLeft ? (wait > 0 ? `Scan in ${wait}s` : `Scan (${mine.scansLeft})`) : "No scans left", !mine.scansLeft || wait > 0);
    const ghost = ghostAllowed(m, mine);
    show("btn-ghost-peek", ghost, "Ghost: peek (20s)", false); show("btn-ghost-delay", ghost, "Ghost: delay the ping", false);
    $("powers").classList.toggle("hidden", ["btn-cloak", "btn-decoy", "btn-trap", "btn-scan", "btn-ghost-peek", "btn-ghost-delay"].every(id => $(id).classList.contains("hidden")));
}

/* ---------- Rendering ---------- */
function renderFeed() {
    const entries = Object.entries(game.log || {}).map(([id, e]) => ({ id, ...e })).sort((a, b) => (a.at || 0) - (b.at || 0)).slice(-6).reverse();
    setHtml($("feed"), entries.map(e => `<li><span><span class="tag">${fmt(((e.at || game.startedAt) - game.startedAt) / 1000)}</span> ${esc(e.text)}</span>${reactBar(e.id)}</li>`).join(""));
    $("feed-title").classList.toggle("hidden", !entries.length);
}
function sunNote() {
    if (!lastPos) return "";
    const ss = sunsetOf(lastPos.lat, lastPos.lng, new Date()); if (!ss) return "";
    const s = S(), end = Date.now() + (s.hide + (s.duration || 2700)) * 1000;
    if (Date.now() > ss.getTime()) return `The sun has already set (${clock(ss)}). Play somewhere well lit.`;
    if (end > ss.getTime() - 15 * 60000) return `Sunset is at ${clock(ss)}. A game this long would run into the dark. Try a shorter game length.`;
    return `Sunset today: ${clock(ss)}.`;
}

function render() {
    if (!ready || !currentCode || (!me.name && !spectating)) return;
    if (!game) { if (gameLoaded) return; showScreen("s-loading"); return; }
    const players = plist(game);
    if (spectating) { renderSpectate(players, null); return; }
    const mine = game.players[me.id];
    if (!mine) { if (!leaving) exitGame("You were removed from the game."); return; }
    const s = S();
    $("btn-chat").classList.remove("hidden");
    syncChat(mine);
    if (chatOpen) renderChat();
    if (game.event) {
        if (eventsSeeded && game.event.id !== lastEventId) toast(game.event.text);
        lastEventId = game.event.id;
    }
    eventsSeeded = true;
    if (game.status === "lobby") { viewSpec = false; renderLobby(players, mine, s); }
    else if (game.status === "ended") { viewSpec = false; renderEnd(players); }
    else renderPlaying(players, mine, s);
}

function renderLobby(players, mine, s) {
    const m = modeOf(s), isHost = game.host === me.id;
    destroyMap(); destroyReplay(); destroySpecMap(); lastRound = null; endingSent = false; releaseAwake(); startTracking(); setStealth(false);
    document.body.removeAttribute("data-role");
    ["req-overlay", "pause-overlay", "stun-overlay"].forEach(id => $(id).classList.add("hidden"));
    $("bounds-warn").classList.add("hidden"); $("danger-warn").classList.add("hidden");
    showScreen("s-lobby");
    $("lobby-code").textContent = currentCode;
    $("lobby-count").textContent = `${players.length}/${CONFIG.MAX_PLAYERS}`;
    setHtml($("lobby-list"), players.map(p =>
        `<li><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="actions"><span class="tag">${[p.id === game.host ? "Host" : "", p.id === me.id ? "You" : "", p.ready ? "Ready" : "", p.loc ? "Location on" : "Location off"].filter(Boolean).join(" · ")}</span>${isHost && p.id !== me.id ? `<button class="mini danger" data-act="kick" data-id="${p.id}" type="button">Remove</button>` : ""}</span></li>`).join(""));
    $("btn-ready").textContent = mine.ready ? "Not ready" : "I'm ready";
    setHtml($("mode-list"), Object.entries(MODES).map(([k, v]) =>
        `<button class="mode-card${k === m ? " active" : ""}" data-mode="${k}" type="button"${isHost ? "" : " disabled"}><b>${esc(v.name)}</b><span>${esc(v.blurb)}</span></button>`).join(""));
    NUM_KEYS.forEach(k => { const el = $("set-" + k); if (document.activeElement !== el) el.value = String(s[k]); el.disabled = !isHost; });
    document.querySelectorAll(".settings label[data-modes]").forEach(l => l.classList.toggle("hidden", !l.dataset.modes.split(" ").includes(m)));
    $("presets").classList.toggle("hidden", !isHost);
    $("btn-spec-link").classList.toggle("hidden", !(isHost && s.spectate));
    $("settings-hint").textContent = isHost ? (s.radius > 0 ? "The play area is centered on your location when you start." : m === "ctf" ? "Your location becomes the red base. The blue base is placed nearby." : "") : "Only the host can change the mode and settings.";
    $("sun-note").textContent = sunNote();
    const scores = Object.entries(game.scores || {}).sort((a, b) => b[1].pts - a[1].pts);
    $("score-wrap").classList.toggle("hidden", !scores.length);
    $("btn-reset-scores").classList.toggle("hidden", !isHost);
    setHtml($("score-list"), scores.map(([id, sc], i) => `<li><span>${i + 1}. ${esc(sc.name)}</span><span class="tag"><span class="score-pts">${sc.pts} pts</span> · ${sc.wins} win${sc.wins === 1 ? "" : "s"} in ${sc.games}</span></li>`).join(""));
    $("btn-start").classList.toggle("hidden", !isHost);
    $("btn-start").disabled = players.length < CONFIG.MIN_PLAYERS;
    $("lobby-hint").textContent = isHost
        ? (players.length < CONFIG.MIN_PLAYERS ? `Waiting for players. You need at least ${CONFIG.MIN_PLAYERS}.` : "Start whenever everyone is in.")
        : "Waiting for the host to start.";
}

const CATCH_LABEL = { ctf: "Tag", classic: "Catch", infection: "Infect", sardines: "Found them", assassin: "Got them" };
const REQ_TEXT = {
    ctf: n => ["Were you tagged?", `${n} says they tagged you. You'll go to jail for 45 seconds.`, "Yes, I was tagged", "No"],
    pass: n => ["Take the bomb?", `${n} is passing you the bomb. Take it?`, "Take it", "No way"],
    sardines: n => ["Did they find you?", `${n} says they found you. Did they?`, "Yes, they found me", "No"],
    assassin: n => ["Were you taken out?", `${n} says they got you. Were you eliminated?`, "Yes, I'm out", "No"],
    infection: n => ["Were you caught?", `${n} says they caught you. Were you? You'll join their side.`, "Yes, I was caught", "No"],
    classic: n => ["Were you caught?", `${n} says they caught you. Were you caught?`, "Yes, I was caught", "No"]
};

function rowHtml(p, mine, m, s) {
    const shown = shownRole(m, p, mine), t = now(), jailed = (p.jailUntil || 0) > t;
    let cls, label;
    if (m === "assassin") { cls = p.caught ? "caught" : mine.target === p.id ? "target" : "player"; label = p.caught ? "Out" : mine.target === p.id ? "Your target" : "Alive"; }
    else if (m === "bomb") { cls = p.caught ? "caught" : p.bomb ? "bomb" : "player"; label = p.caught ? "Out" : p.bomb ? "Has the bomb" : "Alive"; }
    else { cls = shown + (p.caught ? " caught" : ""); label = roleName(m, shown) + (jailed ? " · In jail" : ""); }
    if (p.id === me.id) label += " · You";
    if (p.id === game.bountyId) label += " · Bounty";
    const kind = rowKind(m, mine, p, s, t);
    let act = "";
    if (kind === "catch" || kind === "pass") {
        const rq = p.catchRequest;
        act = rq ? (rq.by === me.id ? `<span class="tag">Waiting…</span><button class="mini" data-act="cancel" data-id="${p.id}" type="button">Cancel</button>` : `<span class="tag">Pending</span>`)
            : `<button class="mini${kind === "pass" ? " danger" : ""}" data-act="${kind}" data-id="${p.id}" type="button">${kind === "pass" ? "Pass bomb" : CATCH_LABEL[m]}</button>`;
    } else if (kind === "accuse") act = `<button class="mini danger" data-act="accuse" data-id="${p.id}" type="button">Accuse spy</button>`;
    else if (kind === "revive") act = `<button class="mini" data-act="revive" data-id="${p.id}" type="button">Revive</button>`;
    return `<li class="${cls}"><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="actions"><span class="tag">${label}</span>${act}</span></li>`;
}

function renderPlaying(players, mine, s) {
    const m = curMode(), isHost = game.host === me.id, teams = isTeamMode(m), t = now();
    const isHunter = mine.role === "hunter", key = teams ? mine.role : "player", bountyId = game.bountyId || null;
    showScreen("s-game");
    document.body.dataset.role = key;
    if (lastRound !== game.round) {
        lastRound = game.round; lastPing = -1; pingSnapshot = []; pingHist = {}; lastPingPos = {}; myTrail = []; trapHandled = new Set();
        endingSent = false; reqSeen = null; boundsWarned = false; radarSig = ""; feedHtml = ""; overlaySig = ""; sosSeen = new Set();
        viewSpec = false; posBuf = []; lastTwistId = game.twist ? game.twist.id : null;
        destroyReplay(); destroyMap(); ensureMap(); renderStyleBtn(); startTracking(); keepAwake(); pushLocation();
    }
    if (!ackedRounds.has(game.round)) {   /* hide the role behind a tap so nobody can peek */
        if (coverRound !== game.round) { coverRound = game.round; $("role-cover").classList.remove("hidden"); $("role-reveal-inner").classList.add("hidden"); }
        $("role-reveal").classList.remove("hidden");
        $("reveal-role").textContent = chipText(m, mine);
        $("reveal-role").className = "reveal-role " + (mine.bomb ? "bomb" : key);
        $("reveal-text").textContent = roleText(m, mine, s);
        buildRules(); $("overlay").classList.remove("hidden");
    }
    $("role-chip").textContent = chipText(m, mine);
    $("role-chip").className = "role-chip " + (mine.bomb ? "bomb" : key);
    $("btn-end").classList.toggle("hidden", !isHost);
    $("btn-pause").classList.toggle("hidden", !isHost);
    $("btn-pause").textContent = game.pausedAt ? "Resume game" : "Pause game";
    $("btn-pin").classList.toggle("hidden", !teams || !!mine.caught);
    const selfOut = !mine.caught && (m === "classic" || m === "infection" ? mine.role !== "hunter" : m === "assassin" || m === "bomb");
    $("btn-caught").classList.toggle("hidden", !selfOut);
    $("btn-caught").textContent = m === "classic" || m === "infection" ? "I got caught" : "I'm out";
    $("out-banner").classList.toggle("hidden", !mine.caught || m === "sardines" || m === "ctf");
    $("pause-overlay").classList.toggle("hidden", !game.pausedAt);
    checkBounds();

    /* confirmation prompt: someone says they caught / found / got / tagged you, or is passing you the bomb */
    const req = mine.catchRequest && !mine.caught ? mine.catchRequest : null;
    $("req-overlay").classList.toggle("hidden", !req);
    if (req) {
        const [title, text, yes, no] = (req.kind === "pass" ? REQ_TEXT.pass : REQ_TEXT[m] || REQ_TEXT.classic)(req.byName);
        $("req-title").textContent = title; $("req-text").textContent = text; $("btn-req-yes").textContent = yes; $("btn-req-no").textContent = no;
        if (reqSeen !== req.at) { reqSeen = req.at; buzz([200, 100, 200]); beep([660, 880]); notify("Manhunt", text); }
    }

    /* twists */
    const tw = game.twist;
    if (tw && tw.id !== lastTwistId) { lastTwistId = tw.id; if (t - tw.at < 8000 && !mine.caught) applyTwist(tw, players, mine, m); }
    const twActive = tw && tw.until > t, revealOn = !!(twActive && tw.type === "reveal");
    $("twist-banner").textContent = twActive ? (tw.type === "freeze" ? "Twist: freeze! Don't move." : "Twist: everyone is revealed on the map!") : "";
    $("twist-banner").classList.toggle("hidden", !(twActive && (tw.type === "freeze" || tw.type === "reveal")));

    /* anything that makes you stand still: trap, jail, freeze twist */
    let halt = null;
    if ((mine.stunUntil || 0) > t) halt = ["Stunned by a trap!", "Stand still for", mine.stunUntil];
    else if ((mine.jailUntil || 0) > t) halt = ["You're in jail!", "Wait here for", mine.jailUntil];
    else if (twActive && tw.type === "freeze" && frozenByTwist(m, mine) && !mine.caught) halt = ["Twist: freeze!", "Stand still for", tw.until];
    $("stun-overlay").classList.toggle("hidden", !halt);
    if (halt) { $("stun-title").textContent = halt[0]; $("stun-text").textContent = halt[1]; $("stun-left").textContent = Math.max(1, Math.ceil((halt[2] - t) / 1000)); }

    const elapsed = elapsedNow();
    if (!endingSent && !game.pausedAt) {
        if (isOver(m, players, game)) { endingSent = true; finishGame("allCaught"); }
        else if (s.duration > 0 && elapsed >= s.duration) { endingSent = true; finishGame("time"); }
    }
    tickBomb(mine); tickTraps(players, mine); tickMission(mine, elapsed); tickDanger(players, mine, s);
    tickHost(players, s, m); tickDrop(mine, players, m); tickCtf(players, mine, s, elapsed);
    const scoreLine = m === "ctf" && game.score ? `Red ${game.score.red || 0} - ${game.score.blue || 0} Blue (first to ${s.ctfTarget})` : "";
    $("time-left").textContent = [scoreLine, s.duration > 0 ? `Game ends in ${fmt(s.duration - elapsed)}` : ""].filter(Boolean).join(" · ");

    /* clock and pings */
    const receives = receivesPings(m, mine, bountyId), receivesBase = receivesPings(m, mine, null), warned = isWarned(m, mine, players, bountyId);
    if (elapsed < s.hide) {
        $("clock-label").textContent = teams && m !== "ctf" ? (isHunter ? (m === "sardines" ? "Sardines are hiding" : "Hiders are hiding") : "Time to hide") : "Spread out";
        $("clock-time").textContent = fmt(s.hide - elapsed);
        $("hide-wait").textContent = teams && m !== "ctf" ? (isHunter ? "Stay put until the timer hits zero." : "Get out of sight. Nobody can see you yet.") : m === "bomb" ? "Spread out. The first ping and the bomb's fuse start when the timer ends." : m === "ctf" ? "Get to know the area. Flags can't be taken until the timer ends." : "Spread out. Your first ping comes when the timer ends.";
        $("map-status").textContent = "";
        setPhase(elapsed / s.hide * 100, false);
    } else {
        const since = elapsed - s.hide - (game.pingShift || 0), idx = Math.floor(since / s.ping);
        if (idx > lastPing) {
            lastPing = idx;
            if (receives) { takeSnapshot(players, mine, since); radarSig = ""; drawPings(); }
            if (receives || warned) {
                flashPing(); buzz(250); beep([880, 1100]);
                let msg;
                if (bountyId === me.id) msg = "You're the bounty! Everyone can see you.";
                else if (m === "ctf") msg = "Ping! Enemy positions updated. They can see you too.";
                else if (m === "assassin") msg = "Ping! You can see your target, and your hunter can see you.";
                else if (m === "bomb") msg = receives ? "Ping! The bomb holder is on the map." : "Everyone just saw where you are!";
                else if (receives && !receivesBase) msg = warned ? "Ping! The bounty is on the map, and hunters can see you." : "Ping! The bounty is on the map.";
                else if (receives) msg = pingSnapshot.length ? "Ping! Locations updated." : "Ping! No locations yet.";
                else msg = "Hunters just got a ping of your location. Move!";
                toast(msg); notify("Ping!", msg);
            }
        }
        const remain = s.ping * (Math.max(idx, lastPing) + 1) - since;
        $("clock-label").textContent = "Next ping in"; $("clock-time").textContent = fmt(remain); $("hide-wait").textContent = "";
        setPhase((1 - remain / s.ping) * 100, true);
        if (receives) {
            let txt = pingSnapshot.length ? `${pingSnapshot.length} location${pingSnapshot.length > 1 ? "s" : ""} pinged.` : "No locations in this ping.";
            if (pingSnapshot.length && lastPos) {
                const near = pingSnapshot.map(p => ({ p, d: dist(lastPos, p) })).sort((a, b) => a.d - b.d)[0], dir = `${fmtDist(near.d)} ${compass(bearing(lastPos, near.p))}`;
                txt += m === "assassin" ? ` Your target was ${dir} away.` : m === "bomb" ? ` The bomb was ${dir} away.` : !receivesBase ? ` The bounty was ${dir} away.` : ` Closest: ${near.p.name}, ${dir}.`;
            }
            if (s.fuzzy && pingSnapshot.some(p => p.fr > 5)) txt += " Pings are fuzzy for now, so look inside the red circles.";
            $("map-status").textContent = txt;
        } else $("map-status").textContent = warned ? "Others can see your position at each ping." : "";
    }
    const a = areaNow(), osig = JSON.stringify([a && Math.round(a.r), !!game.base, !!game.flags, pingSnapshot.length]);
    if (osig !== overlaySig) { overlaySig = osig; drawOverlays(); }
    updateRadar(receives && elapsed >= s.hide);

    /* status line: safe base or flags */
    const bs = $("base-status");
    if (m === "ctf" && game.flags) { bs.classList.remove("hidden"); bs.textContent = ctfStatus(players, mine); }
    else if (game.base && (m === "classic" || m === "infection" || m === "sardines")) {
        bs.classList.remove("hidden");
        if (isHunter) bs.textContent = "Safe base (green circle): hiders standing in it can't be caught.";
        else {
            const left = Math.max(0, CONFIG.BASE_BUDGET - (mine.baseUsed || 0)), inside = lastPos && dist(lastPos, game.base) <= game.base.r;
            bs.textContent = inside ? `You're in the safe base. ${left}s of cover left.` : `Safe base (green circle): ${left}s of cover left in total.`;
        }
    } else bs.classList.add("hidden");

    renderPowers(mine, elapsed); renderSos(); renderFeed();
    syncPins(mine, m); syncLive(players, mine, m, revealOn); syncFlags();
    $("team-title").textContent = teams && m !== "ctf" ? (isHunter || mine.role === "spy" ? (mine.role === "spy" ? "Everyone" : "Players") : (m === "sardines" ? "Sardines" : "Hiders")) : "Players";
    setHtml($("team-list"), players.filter(p => visibleTo(m, p, mine)).map(p => rowHtml(p, mine, m, s)).join(""));
    if (viewSpec && mine.caught) renderSpectate(players, mine);
    updateStealth();
}
function setPhase(pct, pinging) {
    const bar = $("phase-bar"); bar.classList.toggle("pinging", pinging);
    bar.firstElementChild.style.width = Math.max(0, Math.min(100, pct)) + "%";
}

function awardRows(m, players) {
    const rows = [], byBest = (key, label, unit) => {
        const top = [...players].sort((a, b) => (b[key] || 0) - (a[key] || 0))[0];
        if (top && top[key]) rows.push([label, `${top.name} · ${top[key]} ${unit}${top[key] > 1 ? "s" : ""}`]);
    };
    const t = p => fmt((p.caughtAt - game.startedAt) / 1000), out = players.filter(p => p.caught && p.caughtAt && game.startedAt).sort((a, b) => a.caughtAt - b.caughtAt);
    if (m === "classic" || m === "infection") {
        const counts = {}; players.forEach(p => { if (p.caughtBy) counts[p.caughtBy] = (counts[p.caughtBy] || 0) + 1; });
        const top = Object.entries(counts).sort((a, b) => b[1] - a[1])[0];
        if (top && game.players[top[0]]) rows.push([m === "infection" ? "Top infector" : "Top hunter", `${game.players[top[0]].name} · ${top[1]} catch${top[1] > 1 ? "es" : ""}`]);
        const alive = players.filter(p => p.role !== "hunter" && !p.caught);
        if (alive.length) rows.push(["Never caught", alive.map(p => p.name).join(", ")]);
        const first = out.filter(p => p.role !== "hunter" || p.infected)[0] || out[0];
        if (first) rows.push(["First caught", `${first.name} · ${t(first)}`]);
    } else if (m === "sardines") byBest("finds", "Best seeker", "find");
    else if (m === "ctf") { byBest("captures", "Flag runner", "capture"); byBest("tags", "Top tagger", "tag"); }
    else if (m === "assassin") { byBest("kills", "Most takedowns", "takedown"); if (out[0]) rows.push(["First out", `${out[0].name} · ${t(out[0])}`]); }
    else if (out[0]) { rows.push(["First to blow up", `${out[0].name} · ${t(out[0])}`]); const alive = players.filter(p => !p.caught); if (alive.length) rows.push(["Still standing", alive.map(p => p.name).join(", ")]); }
    const far = Object.values(game.trails || {}).sort((a, b) => (b.d || 0) - (a.d || 0))[0];
    if (far && far.d > 0) rows.push(["Most distance", `${far.name} · ${fmtDist(far.d)}`]);
    const b = game.bountyId && players.find(p => p.id === game.bountyId);
    if (b) rows.push(["Bounty", b.caught ? `${b.name} was caught${b.caughtBy && game.players[b.caughtBy] ? " by " + game.players[b.caughtBy].name : ""}` : `${b.name} survived`]);
    return rows;
}

function renderEnd(players) {
    stopTracking(); releaseAwake(); showScreen("s-end"); setStealth(false);
    document.body.removeAttribute("data-role");
    ["req-overlay", "pause-overlay", "stun-overlay"].forEach(id => $(id).classList.add("hidden"));
    $("bounds-warn").classList.add("hidden"); $("danger-warn").classList.add("hidden");
    const m = curMode(), out = outcome(m, players, game), pts = scoresFor(m, players, out, game, game.endedAt), key = currentCode + "-" + game.round;
    if (endSeenKey !== key) { endSeenKey = key; endSeenAt = Date.now(); }
    $("end-title").textContent = out.title; $("end-title").className = "end-title " + out.cls; $("end-sub").textContent = out.sub;
    setHtml($("end-badges"), endBadgeIds.map(id => `<li><span><b>New badge: ${esc(BADGES[id].name)}</b><br><span class="tag">${esc(BADGES[id].desc)}</span></span></li>`).join(""));
    setHtml($("end-awards"), awardRows(m, players).map(([k, v]) => `<li><span>${esc(k)}</span><span class="tag">${esc(v)}</span></li>`).join("") || `<li><span class="tag">No highlights this time.</span></li>`);
    setHtml($("end-list"), players.map(p => {
        const label = isTeamMode(m) ? roleName(m, p.role) : p.caught ? "Out" : "Survived";
        const when = p.caught && p.caughtAt && game.startedAt ? ` · out at ${fmt((p.caughtAt - game.startedAt) / 1000)}` : "";
        const walked = ((game.trails || {})[p.id] || {}).d, cls = p.caught ? "caught" : out.winners.has(p.id) ? "player" : "";
        return `<li class="${cls}"><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="tag">${label}${when}${walked ? " · walked " + fmtDist(walked) : ""} · <span class="score-pts">+${pts[p.id] || 0}</span></span></li>`;
    }).join(""));
    $("btn-lobby").classList.toggle("hidden", game.host !== me.id);
    renderVotes();
    uploadTrail(); recordStats(out, players);
    if (confettiRound !== game.round) {
        confettiRound = game.round;
        confetti({ "win-hunters": ["#ff6b57", "#f2b134", "#e8eef2"], "win-hiders": ["#4fd18b", "#f2b134", "#e8eef2"], "win-spy": ["#b794ff", "#f2b134", "#e8eef2"], "win-blue": ["#4aa3ff", "#e8eef2", "#f2b134"], "win-amber": ["#f2b134", "#e8eef2", "#4aa3ff"] }[out.cls]);
    }
}
function shareResult() {
    const m = curMode(), out = outcome(m, plist(game), game);
    shareText("Manhunt", `Manhunt (${MODES[m].name}): ${out.title}! ${plist(game).length} players, game ${currentCode}. Play with us:`, `${location.origin}${location.pathname}`);
}

/* ---------- Notifications button ---------- */
function renderNotifyBtn() {
    const b = $("btn-notify");
    if (!("Notification" in window)) { b.classList.add("hidden"); return; }
    b.textContent = Notification.permission === "granted" ? "Notifications on (while the app stays open)" : "Turn on notifications";
}


/* ---------- Extras: cleanup ---------- */
function clearExtras() {
    [pinMarkers, liveMarkers, flagMarkers].forEach(o => { Object.keys(o).forEach(k => { try { o[k].remove(); } catch (e) { } delete o[k]; }); });
    if (dropMarker) { dropMarker.remove(); dropMarker = null; }
    pinMode = false; peekUntil = 0;
}

/* ---------- Spectating (outsiders watch live; eliminated players watch with a 30 second delay) ---------- */
const specColor = p => p.role === "hunter" || p.role === "red" ? "#ff6b57" : p.role === "blue" ? "#4aa3ff" : p.role === "spy" ? "#b794ff" : p.role === "hider" ? "#4fd18b" : "#f2b134";
function ensureSpecMap() {
    if (specMap) return;
    try { specMap = new maplibregl.Map({ container: "spec-map", style: STYLES[styleKey].style, center: [0, 20], zoom: 2 }); specMap.addControl(new maplibregl.NavigationControl({ showCompass: true }), "top-right"); specFitted = false; }
    catch (e) { specMap = null; }
}
function destroySpecMap() {
    Object.keys(specMarkers).forEach(k => { try { specMarkers[k].remove(); } catch (e) { } delete specMarkers[k]; });
    if (specMap) { try { specMap.remove(); } catch (e) { } } specMap = null; specFitted = false;
}
function renderSpectate(players, mine) {
    const m = curMode(), t = now(), delay = spectating ? 0 : 30000;
    showScreen("s-spectate");
    $("spec-title").textContent = MODES[m].name;
    $("spec-note").textContent = game.status === "lobby" ? "The game hasn't started yet." : game.status === "ended" ? "The game has ended." : delay ? "You're out. This view is 30 seconds behind." : "Live view.";
    $("spec-clock").textContent = game.status === "playing" && game.startedAt ? fmt(elapsedNow()) : "";
    ensureSpecMap();
    if (game.status === "playing" && (!posBuf.length || t - posBuf[posBuf.length - 1].t > 4000)) {
        const pos = {}; players.forEach(p => { if (p.lat != null) pos[p.id] = { lat: p.lat, lng: p.lng }; });
        posBuf.push({ t, pos }); if (posBuf.length > 40) posBuf.shift();
    }
    let pos = {};
    if (delay) { const f = [...posBuf].reverse().find(e => e.t <= t - delay); pos = f ? f.pos : {}; }
    else players.forEach(p => { if (p.lat != null) pos[p.id] = { lat: p.lat, lng: p.lng }; });
    if (specMap) {
        Object.keys(specMarkers).forEach(id => { if (!pos[id]) { specMarkers[id].remove(); delete specMarkers[id]; } });
        players.forEach(p => {
            if (!pos[p.id]) return;
            let mk = specMarkers[p.id];
            if (!mk) { const el = document.createElement("div"); el.className = "dot ping"; el.style.background = specColor(p); el.textContent = markerFace(p.name, p.emoji); el.title = p.name; mk = specMarkers[p.id] = new maplibregl.Marker({ element: el }); }
            mk.setLngLat([pos[p.id].lng, pos[p.id].lat]).addTo(specMap);
        });
        const pts = Object.values(pos);
        if (!specFitted && pts.length) { specFitted = true; const lats = pts.map(x => x.lat), lngs = pts.map(x => x.lng); try { specMap.fitBounds([[Math.min(...lngs) - 0.0005, Math.min(...lats) - 0.0005], [Math.max(...lngs) + 0.0005, Math.max(...lats) + 0.0005]], { padding: 40, maxZoom: 18 }); } catch (e) { } }
    }
    setHtml($("spec-list"), players.map(p => `<li class="${p.role || ""}${p.caught ? " caught" : ""}"><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="tag">${p.role ? roleName(m, p.role) : ""}${p.caught ? " · out" : ""}${p.id === game.bountyId ? " · bounty" : ""}</span></li>`).join(""));
    const entries = Object.values(game.log || {}).sort((a, b) => (a.at || 0) - (b.at || 0)).slice(-6).reverse();
    setHtml($("spec-feed"), entries.map(e => `<li><span class="tag">${fmt(((e.at || game.startedAt) - game.startedAt) / 1000)}</span> ${esc(e.text)}</li>`).join(""));
}

/* ---------- Random twists (host fires them) ---------- */
const TWIST_TEXT = {
    bonusPing: "Twist: bonus ping! Positions just updated.", bonusCloak: "Twist: everyone gets a free cloak!", freeze: "Twist: freeze! Don't move.",
    shrink: "Twist: the play area shrank!", reveal: "Twist: everyone is revealed on the map for 15 seconds!", swap: "Twist: targets swapped! Check your new target."
};
async function fireTwist(players, s, m) {
    const pool = twistPool(m, s.twists, s), t = now();
    const u = { twistAt: t + (s.twists === 2 ? rand(150, 240) : rand(240, 360)) * 1000 };
    if (!pool.length) { await update(gref(), u); return; }
    const type = pool[Math.floor(Math.random() * pool.length)], dur = { freeze: s.twists === 2 ? 30 : 15, reveal: 15 }[type] || 0;
    u.twist = { id: uid(), type, at: t, until: t + dur * 1000 };
    if (type === "bonusCloak") players.filter(p => hasPowers(m, p)).forEach(p => { u[`players/${p.id}/cloaks`] = (p.cloaks || 0) + 1; });
    if (type === "shrink" && game.area) u["area/r"] = Math.round(game.area.r * 0.85);
    if (type === "swap") { const alive = shuffle(players.filter(p => !p.caught).map(p => p.id)); alive.forEach((id, i) => { u[`players/${id}/target`] = alive[(i + 1) % alive.length]; }); }
    await update(gref(), evt(TWIST_TEXT[type], u));
}
function applyTwist(tw, players, mine, m) {
    flashPing(); buzz([150, 80, 150]); beep([520, 780]);
    if (tw.type === "bonusPing" && receivesPings(m, mine, game.bountyId)) { takeSnapshot(players, mine, elapsedNow() - S().hide); radarSig = ""; drawPings(); }
}
const frozenByTwist = (m, mine) => (m === "classic" || m === "infection" || m === "sardines") ? mine.role === "hunter" : m === "assassin" ? !mine.caught : m === "bomb" ? !!mine.bomb : true;

/* ---------- Supply drops ---------- */
async function fireDrop(players, s) {
    const a = areaNow(); let c = a ? { lat: a.lat, lng: a.lng } : null; const r = a ? a.r * 0.7 : 220;
    if (!c) {
        const ps = players.filter(p => p.lat != null);
        if (!ps.length) { await update(gref(), { dropAt: now() + 60000 }); return; }
        c = { lat: ps.reduce((x, p) => x + p.lat, 0) / ps.length, lng: ps.reduce((x, p) => x + p.lng, 0) / ps.length };
    }
    const d = destination(c.lat, c.lng, rand(0, 360), rand(40, r));
    await update(gref(), evt("A supply drop landed! Check the map.", { drop: { id: uid(), lat: d.lat, lng: d.lng, at: now() }, dropAt: now() + rand(240, 420) * 1000 }));
}
function syncDropMarker(d) {
    if (!map || !d) { if (dropMarker) { dropMarker.remove(); dropMarker = null; } return; }
    if (!dropMarker) { const el = document.createElement("div"); el.className = "dot drop"; el.textContent = "+"; dropMarker = new maplibregl.Marker({ element: el }); }
    dropMarker.setLngLat([d.lng, d.lat]).addTo(map);
}
function tickDrop(mine, players, m) {
    const d = game.drop, st = $("drop-status"), t = now();
    if (!d || d.lat == null || d.claimedBy || game.pausedAt) { st.classList.add("hidden"); syncDropMarker(null); return; }
    syncDropMarker(d); st.classList.remove("hidden");
    const left = fmt(180 - (t - d.at) / 1000);
    if (!lastPos) { st.textContent = `Supply drop on the map. ${left} left.`; return; }
    const dd = dist(lastPos, d);
    st.textContent = `Supply drop: ${fmtDist(dd)} ${compass(bearing(lastPos, d))}. First one there gets a power-up. ${left} left.`;
    if (dd < CONFIG.DROP_R && !mine.caught && !claimBusy) claimDrop(mine, m);
}
async function claimDrop(mine, m) {
    claimBusy = true;
    try {
        const res = await runTransaction(ref(db, `games/${currentCode}/drop/claimedBy`), cur => cur == null ? me.id : undefined);
        if (!res.committed) return;
        const reward = dropReward(m, mine), u = {}, base = `players/${me.id}/`;
        if (reward === "scan") u[base + "scansLeft"] = (mine.scansLeft || 0) + 1;
        else if (reward === "trap") u[base + "traps"] = (mine.traps || 0) + 1;
        else if (reward === "decoy") u[base + "decoys"] = (mine.decoys || 0) + 1;
        else u[base + "cloaks"] = (mine.cloaks || 0) + 1;
        await update(gref(), evt(`${me.name} grabbed the supply drop!`, u));
        toast(`You got: ${{ scan: "an extra scan", trap: "a trap", decoy: "a decoy", cloak: "a cloak" }[reward]}!`); buzz(200); beep([880, 1320]);
    } finally { claimBusy = false; }
}
function tickHost(players, s, m) {
    if (game.host !== me.id || game.pausedAt) return;
    const t = now();
    if (s.twists && game.twistAt && t >= game.twistAt && !twistBusy) { twistBusy = true; fireTwist(players, s, m).catch(() => { }).finally(() => { twistBusy = false; }); }
    if (s.drops && m !== "bomb" && game.dropAt && t >= game.dropAt && !dropBusy) { dropBusy = true; fireDrop(players, s).catch(() => { }).finally(() => { dropBusy = false; }); }
    if (game.drop && (game.drop.claimedBy || game.drop.lat == null || t - game.drop.at > 180000)) update(gref(), { drop: null });
}

/* ---------- Capture the Flag ---------- */
function tickCtf(players, mine, s, elapsed) {
    if (curMode() !== "ctf" || !game.flags || !lastPos || game.pausedAt || elapsed < s.hide || ctfBusy || (mine.jailUntil || 0) > now()) return;
    const F = game.flags, my = mine.role, en = my === "red" ? "blue" : "red";
    if (F[en].carrier == null && dist(lastPos, F[en]) < CONFIG.FLAG_R) {
        ctfBusy = true;
        runTransaction(ref(db, `games/${currentCode}/flags/${en}/carrier`), cur => cur == null ? me.id : undefined)
            .then(r => { if (r.committed) { toast("You have the flag! Run it back to your base."); buzz(200); update(gref(), evt(`${me.name} grabbed the ${en} flag!`)); } })
            .catch(() => { }).finally(() => { ctfBusy = false; });
    } else if (F[en].carrier === me.id && F[my].carrier == null && dist(lastPos, F[my]) < CONFIG.FLAG_R) {
        ctfBusy = true;
        const sc = game.score || {};
        update(gref(), evt(`${me.name} captured the ${en} flag for the ${my} team!`, { [`flags/${en}/carrier`]: null, [`score/${my}`]: (sc[my] || 0) + 1, [`players/${me.id}/captures`]: (mine.captures || 0) + 1 }))
            .then(() => { toast("Flag captured! Point for your team."); buzz([200, 100, 200]); beep([880, 1100, 1320]); }).catch(() => { }).finally(() => { ctfBusy = false; });
    }
}
function syncFlags() {
    if (!map) return;
    ["red", "blue"].forEach(k => {
        const f = game.flags && game.flags[k];
        if (!f) { if (flagMarkers[k]) { flagMarkers[k].remove(); delete flagMarkers[k]; } return; }
        if (!flagMarkers[k]) { const el = document.createElement("div"); el.className = "dot flag " + k; el.textContent = "F"; flagMarkers[k] = new maplibregl.Marker({ element: el }); }
        flagMarkers[k].setLngLat([f.lng, f.lat]).addTo(map);
    });
}
function ctfStatus(players, mine) {
    const F = game.flags, my = mine.role, en = my === "red" ? "blue" : "red", nameOf = id => (game.players[id] || {}).name || "Someone";
    if (F[en].carrier === me.id) return "You have the flag! Carry it back to your base while your own flag is home.";
    if (F[my].carrier) return `${nameOf(F[my].carrier)} has YOUR flag! Tag them.`;
    if (F[en].carrier) return `${nameOf(F[en].carrier)} (your team) is carrying their flag. Cover them!`;
    return `Take the ${en} flag from their base (blue or red square on the map).`;
}

/* ---------- Live teammates, reveals, ghost peek ---------- */
function liveWho(players, mine, m, revealOn) {
    const want = [], add = p => { if (p.id !== me.id && p.lat != null && !want.includes(p)) want.push(p); }, t = now();
    if (m === "ctf" && game.flags) {
        players.forEach(p => { if (p.role === mine.role) add(p); });
        const c = game.flags[mine.role] && game.flags[mine.role].carrier; if (c) players.filter(p => p.id === c).forEach(add);
    }
    if (revealOn || peekUntil > t) players.filter(p => !p.caught).forEach(add);
    return want;
}
function syncLive(players, mine, m, revealOn) {
    if (!map) return;
    const want = liveWho(players, mine, m, revealOn), ids = new Set(want.map(p => p.id));
    Object.keys(liveMarkers).forEach(id => { if (!ids.has(id)) { liveMarkers[id].remove(); delete liveMarkers[id]; } });
    want.forEach(p => {
        let mk = liveMarkers[p.id];
        if (!mk) { const el = document.createElement("div"); el.className = "dot live"; el.style.background = specColor(p); el.title = p.name; mk = liveMarkers[p.id] = new maplibregl.Marker({ element: el }); }
        mk.setLngLat([p.lng, p.lat]).addTo(map);
    });
}

/* ---------- Ghost powers ---------- */
async function ghostPeek() {
    if (!ghostAllowed(curMode(), game.players[me.id])) return;
    peekUntil = now() + 20000; await update(gref(), { [`players/${me.id}/ghostUsed`]: true }); toast("You can see everyone on your map for 20 seconds.");
}
async function ghostDelay() {
    if (!ghostAllowed(curMode(), game.players[me.id])) return;
    await update(gref(), evt("A ghost delayed the next ping by 20 seconds.", { [`players/${me.id}/ghostUsed`]: true, pingShift: (game.pingShift || 0) + 20 }));
}

/* ---------- Team pins ---------- */
const pinTeam = (mine, m) => !isTeamMode(m) ? null : mine.role === "spy" ? "hunters" : channelsFor(m, mine, "playing")[1] || null;
function syncPins(mine, m) {
    if (!map) return;
    const chans = isTeamMode(m) ? channelsFor(m, mine, "playing").slice(1) : [], t = now();
    const vis = Object.entries(game.pins || {}).filter(([, p]) => chans.includes(p.team) && t - p.at < 300000);
    const ids = new Set(vis.map(([id]) => id));
    Object.keys(pinMarkers).forEach(id => { if (!ids.has(id)) { pinMarkers[id].remove(); delete pinMarkers[id]; } });
    vis.forEach(([id, p]) => {
        let mk = pinMarkers[id];
        if (!mk) { const el = document.createElement("div"); el.className = "pin " + p.team; el.textContent = `${p.name}: ${p.text}`; mk = pinMarkers[id] = new maplibregl.Marker({ element: el }).setLngLat([p.lng, p.lat]); mk.addTo(map); }
        mk.getElement().style.opacity = t - p.at > 240000 ? "0.5" : "1";
    });
}
async function placePin(lat, lng) {
    const mine = game.players[me.id], team = pinTeam(mine, curMode()); if (!team) return;
    const old = Object.entries(game.pins || {}).filter(([, p]) => p.by === me.id).sort((a, b) => a[1].at - b[1].at), u = {};
    old.slice(0, Math.max(0, old.length - 2)).forEach(([id]) => { u[`pins/${id}`] = null; });   /* keep at most 3 pins each */
    u[`pins/${uid()}`] = { team, by: me.id, name: me.name, lat, lng, text: pinLabel, at: now() };
    pinMode = false; $("pin-bar").classList.add("hidden");
    await update(gref(), u);
}

/* ---------- Compass radar ---------- */
function applyHeading() { const g = $("radar-rot"); if (g) g.setAttribute("transform", compassOn ? `rotate(${(-heading).toFixed(1)})` : ""); }
function onOrient(e) {
    let h = null;
    if (typeof e.webkitCompassHeading === "number") h = e.webkitCompassHeading;
    else if (typeof e.alpha === "number" && (e.absolute || e.type === "deviceorientationabsolute")) h = (360 - e.alpha) % 360;
    if (h === null) return;
    heading = h; applyHeading();
}
function stopCompass() {
    window.removeEventListener("deviceorientationabsolute", onOrient, true); window.removeEventListener("deviceorientation", onOrient, true);
    compassOn = false; applyHeading(); $("btn-compass").textContent = "Compass: off";
}
async function toggleCompass() {
    if (compassOn) { stopCompass(); return; }
    try {
        if (window.DeviceOrientationEvent && typeof DeviceOrientationEvent.requestPermission === "function") {
            if ((await DeviceOrientationEvent.requestPermission()) !== "granted") { toast("Compass permission was denied."); return; }
        }
    } catch (e) { }
    window.addEventListener("deviceorientationabsolute", onOrient, true); window.addEventListener("deviceorientation", onOrient, true);
    compassOn = true; $("btn-compass").textContent = "Compass: on"; toast("Hold your phone flat. The top of the radar is where you're facing.");
}

/* ---------- Stealth screen ---------- */
function setStealth(on) {
    stealth = on; $("stealth-overlay").classList.toggle("hidden", !on); document.body.classList.toggle("stealth-on", on); setQuiet(on);
    if (on) keepAwake();
}
function updateStealth() {
    if (!stealth) return;
    $("stealth-time").textContent = $("clock-time").textContent;
    $("stealth-alert").textContent = dangerMsg || $("clock-label").textContent;
}

/* ---------- Votes for the next game ---------- */
async function castVote(mode) { await update(gref(), { [`votes/${me.id}`]: (game.votes || {})[me.id] === mode ? null : mode }); }
function renderVotes() {
    const { counts } = tallyVotes(game.votes), mine = (game.votes || {})[me.id];
    setHtml($("vote-list"), Object.entries(MODES).map(([k, v]) => `<button class="mode-card vote-card${mine === k ? " active" : ""}" data-vote="${k}" type="button"><b>${esc(v.name)}</b><span>${counts[k] || 0} vote${counts[k] === 1 ? "" : "s"}</span></button>`).join(""));
}

/* ---------- Share card (a picture of the result) ---------- */
function wrapLines(ctx, text, maxW) {
    const words = String(text).split(" "), lines = []; let cur = "";
    words.forEach(w => { const t = cur ? cur + " " + w : w; if (ctx.measureText(t).width > maxW && cur) { lines.push(cur); cur = w; } else cur = t; });
    if (cur) lines.push(cur); return lines;
}
async function shareCard() {
    const m = curMode(), players = plist(game), out = outcome(m, players, game), pts = scoresFor(m, players, out, game, game.endedAt);
    const cv = document.createElement("canvas"); cv.width = 1080; cv.height = 1350;
    const ctx = cv.getContext && cv.getContext("2d"); if (!ctx) { shareResult(); return; }
    const g = ctx.createLinearGradient(0, 0, 0, 1350); g.addColorStop(0, "#172a38"); g.addColorStop(1, "#101c26"); ctx.fillStyle = g; ctx.fillRect(0, 0, 1080, 1350);
    ctx.strokeStyle = "rgba(242,177,52,.18)"; ctx.lineWidth = 3;[160, 280, 400, 520].forEach(r => { ctx.beginPath(); ctx.arc(900, 200, r, 0, Math.PI * 2); ctx.stroke(); });
    ctx.fillStyle = "#e8eef2"; ctx.font = "800 70px 'Bricolage Grotesque', sans-serif"; ctx.fillText("Manhunt", 80, 150);
    ctx.fillStyle = "#8fa6b5"; ctx.font = "600 36px 'Instrument Sans', sans-serif"; ctx.fillText(MODES[m].name, 80, 210);
    ctx.fillStyle = { "win-hunters": "#ff6b57", "win-hiders": "#4fd18b", "win-spy": "#b794ff", "win-blue": "#4aa3ff", "win-amber": "#f2b134" }[out.cls]; ctx.font = "800 104px 'Bricolage Grotesque', sans-serif";
    let y = 380; wrapLines(ctx, out.title, 920).slice(0, 3).forEach(l => { ctx.fillText(l, 80, y); y += 116; });
    ctx.fillStyle = "#8fa6b5"; ctx.font = "400 38px 'Instrument Sans', sans-serif"; wrapLines(ctx, out.sub, 920).slice(0, 2).forEach(l => { ctx.fillText(l, 80, y); y += 52; });
    y = Math.max(y + 50, 720); ctx.font = "600 44px 'Instrument Sans', sans-serif";
    [...players].sort((a, b) => (pts[b.id] || 0) - (pts[a.id] || 0)).slice(0, 6).forEach((p, i) => {
        ctx.fillStyle = out.winners.has(p.id) ? "#f2b134" : "#e8eef2"; ctx.textAlign = "left"; ctx.fillText(`${i + 1}. ${p.name}`, 80, y);
        ctx.textAlign = "right"; ctx.fillText(`${pts[p.id] || 0} pts`, 1000, y); y += 82;
    });
    ctx.textAlign = "left"; ctx.fillStyle = "#8fa6b5"; ctx.font = "400 34px 'Instrument Sans', sans-serif"; ctx.fillText(`Game ${currentCode} · ${players.length} players`, 80, 1270);
    cv.toBlob(async blob => {
        if (!blob) { shareResult(); return; }
        const file = new File([blob], "manhunt-result.png", { type: "image/png" });
        if (navigator.canShare && navigator.canShare({ files: [file] })) { try { await navigator.share({ files: [file], title: "Manhunt" }); } catch (e) { /* cancelled */ } }
        else { const a = document.createElement("a"); a.href = URL.createObjectURL(blob); a.download = "manhunt-result.png"; a.click(); toast("Saved the picture."); }
    });
}

/* ---------- Game history (kept on this phone) ---------- */
const loadHist = () => { try { return JSON.parse(localStorage.getItem("mh_history")) || []; } catch (e) { return []; } };
function saveHistory(players, out, pts) {
    const m = curMode(), mine = players.find(p => p.id === me.id); if (!mine) return;
    const trails = Object.entries(game.trails || {}).map(([id, t]) => ({ name: t.name, emoji: (game.players[id] || {}).emoji, pts: t.p, d: t.d })).filter(t => t.pts && t.pts.length > 1);
    const entry = {
        key: currentCode + "-" + game.round, t: Date.now(), mode: m, title: out.title, sub: out.sub, n: players.length, pts: pts[me.id] || 0,
        awards: awardRows(m, players), list: players.map(p => ({ name: p.name, emoji: p.emoji, pts: pts[p.id] || 0, out: !!p.caught })), trails
    };
    const h = loadHist().filter(e => e.key !== entry.key); h.unshift(entry);
    try { localStorage.setItem("mh_history", JSON.stringify(h.slice(0, 8))); }
    catch (e) { entry.trails = []; try { localStorage.setItem("mh_history", JSON.stringify(h.slice(0, 8))); } catch (e2) { } }
}
function histTick() {
    if (!game || !currentCode || spectating || game.status !== "ended") return;
    const key = currentCode + "-" + game.round; if (histSaved.has(key)) return;
    const players = plist(game); if (!players.some(p => p.id === me.id)) return;
    if (Object.keys(game.trails || {}).length >= players.length || Date.now() - endSeenAt > 7000) {
        histSaved.add(key); const m = curMode(), out = outcome(m, players, game); saveHistory(players, out, scoresFor(m, players, out, game, game.endedAt));
    }
}
setInterval(histTick, 2000);
function renderHistoryList() {
    const h = loadHist();
    setHtml($("hist-list"), h.length ? h.map((e, i) => `<li><button class="mode-card" data-h="${i}" type="button"><b>${esc(e.title)}</b><span>${esc(MODES[e.mode] ? MODES[e.mode].name : e.mode)} · ${new Date(e.t).toLocaleDateString()} · ${e.pts} pts</span></button></li>`).join("") : `<li><span class="tag">No games yet. Finished games show up here.</span></li>`);
}
let histOpen = null;
function openHist(i) {
    const e = loadHist()[i]; if (!e) return;
    histOpen = e; destroyReplay();
    $("hist-title").textContent = e.title; $("hist-sub").textContent = `${MODES[e.mode] ? MODES[e.mode].name : e.mode} · ${new Date(e.t).toLocaleString()} · ${e.n} players. ${e.sub || ""}`;
    setHtml($("hist-awards"), (e.awards || []).map(([k, v]) => `<li><span>${esc(k)}</span><span class="tag">${esc(v)}</span></li>`).join(""));
    setHtml($("hist-players"), e.list.map(p => `<li class="${p.out ? "caught" : ""}"><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="tag"><span class="score-pts">+${p.pts}</span></span></li>`).join(""));
    $("btn-hist-replay").classList.toggle("hidden", !(e.trails && e.trails.length)); $("hist-replay-wrap").classList.add("hidden");
    $("hist-detail").classList.remove("hidden");
}

/* ---------- Wire up ---------- */
const on = (id, ev, fn) => $(id).addEventListener(ev, fn);
on("btn-play", "click", () => { landing = false; route(); });
on("logo-link", "click", e => { e.preventDefault(); if (!currentCode) { landing = true; route(); } });
on("btn-name", "click", setName);
on("in-name", "keydown", e => { if (e.key === "Enter") setName(); });
on("btn-create", "click", createGame);
on("btn-join", "click", joinGame);
on("in-code", "keydown", e => { if (e.key === "Enter") joinGame(); });
on("btn-rename", "click", () => { me.name = ""; $("in-name").value = localStorage.getItem("mh_name") || ""; route(); });
on("btn-leave", "click", leave);
on("btn-again", "click", leave);
on("btn-start", "click", startGame);
on("btn-lobby", "click", resetLobby);
on("btn-ready", "click", toggleReady);
on("btn-reset-scores", "click", resetScores);
on("btn-caught", "click", selfCaught);
on("btn-end", "click", endGame);
on("btn-pause", "click", togglePause);
on("btn-sos", "click", sendSos);
on("btn-share", "click", shareInvite);
on("btn-share-result", "click", shareResult);
on("btn-qr", "click", () => { $("qr-img").src = qrUrl(inviteUrl()); $("qr-code").textContent = currentCode; $("qr").classList.remove("hidden"); });
on("btn-qr-close", "click", () => $("qr").classList.add("hidden"));
on("btn-req-yes", "click", () => respondRequest(true));
on("btn-req-no", "click", () => respondRequest(false));
on("btn-cloak", "click", useCloak);
on("btn-decoy", "click", useDecoy);
on("btn-trap", "click", setTrap);
on("btn-scan", "click", useScan);
on("btn-style", "click", cycleStyle);
on("btn-replay", "click", () => startReplay());
on("btn-replay-play", "click", () => toggleReplayPause("btn-replay-play"));
on("btn-hist-play", "click", () => toggleReplayPause("btn-hist-play"));
on("btn-spec-link", "click", () => shareText("Manhunt", `Watch my Manhunt game live! Code: ${currentCode}`, `${location.origin}${location.pathname}?watch=${currentCode}`));
on("btn-watch", "click", () => { viewSpec = true; posBuf = []; specFitted = false; render(); });
on("btn-spec-back", "click", () => { if (spectating) exitGame(); else { viewSpec = false; destroySpecMap(); showScreen("s-game"); render(); } });
on("btn-pin", "click", () => { $("pin-bar").classList.toggle("hidden"); pinMode = false; });
on("pin-bar", "click", e => {
    const b = e.target.closest("button[data-pin]");
    if (b) { pinLabel = b.dataset.pin; pinMode = true; toast("Tap the map to drop it, or use At my location."); }
});
on("btn-pin-here", "click", () => { if (lastPos) placePin(lastPos.lat, lastPos.lng); else toast("Turn on location first."); });
on("btn-pin-cancel", "click", () => { pinMode = false; $("pin-bar").classList.add("hidden"); });
on("btn-ghost-peek", "click", ghostPeek);
on("btn-ghost-delay", "click", ghostDelay);
on("btn-compass", "click", toggleCompass);
on("btn-stealth", "click", () => setStealth(true));
on("stealth-overlay", "click", () => { const n = Date.now(); if (n - lastTap < 450) setStealth(false); lastTap = n; });
on("vote-list", "click", e => { const b = e.target.closest("button[data-vote]"); if (b) castVote(b.dataset.vote); });
on("btn-share-card", "click", shareCard);
on("btn-history", "click", () => { renderHistoryList(); $("history").classList.remove("hidden"); });
on("btn-history-close", "click", () => $("history").classList.add("hidden"));
on("hist-list", "click", e => { const b = e.target.closest("button[data-h]"); if (b) openHist(Number(b.dataset.h)); });
on("btn-hist-replay", "click", () => { if (histOpen) startReplay(histOpen.trails.map(t => ({ name: t.name, emoji: t.emoji, pts: t.pts })), REPLAY_HISTORY); });
on("btn-hist-close", "click", () => { destroyReplay(); $("hist-detail").classList.add("hidden"); });
on("btn-sound", "click", () => { setSound(!soundEnabled()); renderSoundBtn(); if (soundEnabled()) beep([880]); });
const renderSoundBtn = () => { $("btn-sound").textContent = "Sound: " + (soundEnabled() ? "on" : "off"); };
on("btn-notify", "click", async () => { const r = await askNotify(); renderNotifyBtn(); toast(r === "granted" ? "Notifications on. They show while the app is open in the background." : "Notifications are blocked in your browser settings."); });
on("btn-recenter", "click", () => { if (map && lastPos) map.flyTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); else enableLocation(); });
document.querySelectorAll(".btn-enable-loc").forEach(b => { b.onclick = enableLocation; });
NUM_KEYS.forEach(k => on("set-" + k, "change", e => changeSetting(k, e.target.value)));
on("presets", "click", e => { const b = e.target.closest("button[data-preset]"); if (b) applyPreset(b.dataset.preset); });
on("mode-list", "click", e => { const b = e.target.closest("button[data-mode]"); if (b) applyMode(b.dataset.mode); });
on("btn-copy", "click", () => { navigator.clipboard && navigator.clipboard.writeText(currentCode); $("btn-copy").textContent = "Copied"; setTimeout(() => { $("btn-copy").textContent = "Copy code"; }, 1200); });
on("btn-rules", "click", () => { $("role-reveal").classList.add("hidden"); buildRules(); $("overlay").classList.remove("hidden"); });
on("role-cover", "click", () => { $("role-cover").classList.add("hidden"); $("role-reveal-inner").classList.remove("hidden"); });
on("btn-overlay-ok", "click", () => { if (game && game.round && !$("role-reveal").classList.contains("hidden")) ackedRounds.add(game.round); $("overlay").classList.add("hidden"); });
on("btn-profile", "click", () => { renderProfile(); $("profile").classList.remove("hidden"); });
on("btn-profile-close", "click", () => $("profile").classList.add("hidden"));
on("emoji-grid", "click", e => { const b = e.target.closest("button[data-emoji]"); if (b) setEmoji(b.dataset.emoji); });
on("btn-chat", "click", openChat);
on("btn-chat-close", "click", closeChat);
on("btn-chat-send", "click", sendChat);
on("chat-input", "keydown", e => { if (e.key === "Enter") sendChat(); });
on("chat-chips", "click", e => { const b = e.target.closest("button[data-chip]"); if (b) sendText(b.dataset.chip); });
on("chat-tabs", "click", e => { const b = e.target.closest("button[data-ch]"); if (!b) return; chatTab = b.dataset.ch; markRead(chatTab); renderChat(); renderChatBadge(); });
const reactClick = e => {
    const add = e.target.closest("button[data-rp]"), r = e.target.closest("button[data-rk]");
    if (add) { pickerFor = add.dataset.rp; renderChat(); renderFeed(); }
    else if (r) toggleReact(r.dataset.rk, r.dataset.re);
};
on("chat-log", "click", reactClick);
on("feed", "click", reactClick);
on("sos-list", "click", e => { const b = e.target.closest("button[data-sos]"); if (b) dismissSos(b.dataset.sos); });
on("team-list", "click", e => {
    const b = e.target.closest("button[data-act]"); if (!b) return;
    const id = b.dataset.id, act = b.dataset.act;
    if (act === "catch" || act === "pass") requestOn(id, act); else if (act === "cancel") cancelRequest(id); else if (act === "accuse") accuse(id); else if (act === "revive") revive(id);
});
on("lobby-list", "click", e => { const b = e.target.closest("button[data-act='kick']"); if (b) kick(b.dataset.id); });

/* install as an app */
let installEvt = null;
window.addEventListener("beforeinstallprompt", e => { e.preventDefault(); installEvt = e; $("btn-install").classList.remove("hidden"); });
on("btn-install", "click", async () => { if (!installEvt) return; installEvt.prompt(); await installEvt.userChoice; installEvt = null; $("btn-install").classList.add("hidden"); });
if (/iphone|ipad/i.test(navigator.userAgent) && !navigator.standalone) $("ios-hint").classList.remove("hidden");

setInterval(() => { if (game && currentCode && game.status === "playing") render(); }, 500);
$("in-name").value = me.name;
renderSoundBtn(); renderStyleBtn(); renderNotifyBtn();
init();