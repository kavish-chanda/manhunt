/* ===== Manhunt v6 — Firebase + MapLibre, five game modes ===== */
import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, signInAnonymously } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getDatabase, ref, onValue, get, set, update, remove, runTransaction, serverTimestamp, push, query, limitToLast }
    from "https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js";
import { firebaseConfig } from "./firebase-config.js";
import { $, esc, fmt, fmtLen, fmtDist, uid, rand, shuffle, initial, avatarHtml, markerFace, color, dist, bearing, compass, destination, circle, sunsetOf, clock, qrUrl } from "./util.js";
import { toast, buzz, beep, flashPing, confetti, notify, askNotify, setSound, soundEnabled, reducedMotion } from "./fx.js";
import {
    MODES, modeOf, hasPowers, roleName, blankFields, assignRoles, startFields, scanCooldown, fuzzRadius, isOver, outcome, scoresFor,
    receivesPings, pingTargets, isWarned, sharesLocation, shownRole, visibleTo, channelsFor, rowKind, chipText, roleText, rulesFor
} from "./modes.js";

const CONFIG = {
    MAX_PLAYERS: 20,
    MIN_PLAYERS: 3,            // set to 1 while testing alone (assassin and bomb need 2+)
    MAP_STYLE: "https://tiles.openfreemap.org/styles/liberty",
    BASE_R: 30, BASE_BUDGET: 90, TRAP_R: 25, MISSION_R: 20
};
const DEFAULTS = { mode: "classic", hide: 300, ping: 90, duration: 0, radius: 0, hunters: 0, spy: 1, specials: 0, powers: 1, missions: 0, fuzzy: 0, base: 0, shrink: 0 };
const NUM_KEYS = ["hide", "ping", "duration", "radius", "shrink", "hunters", "spy", "specials", "powers", "missions", "fuzzy", "base"];
const PRESETS = { quick: { hide: 180, ping: 60, duration: 900 }, standard: { hide: 300, ping: 90, duration: 1800 }, marathon: { hide: 600, ping: 120, duration: 0 } };
const CHIPS = {
    all: ["Good game!", "Rematch?", "Where is everyone?"],
    hunters: ["On my way", "Spotted one!", "Need backup", "Which way?"],
    hiders: ["Stay low", "They're close", "Moving now", "Great spot here"]
};
const CHAT_NAMES = { all: "Everyone", hunters: "Hunters", hiders: "Hiders" };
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
        render();
    });
}
function route() {
    if (!ready) return;
    $("btn-chat").classList.toggle("hidden", !currentCode || !game);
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
    stopTracking(); destroyMap(); destroyReplay(); releaseAwake(); closeAllChat();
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
async function resetScores() { if (confirm("Reset the series scoreboard?")) await update(gref(), { scores: null }); }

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
    if (s.radius > 0 && !lastPos) { $("err-lobby").textContent = "Turn on your location first. The play area is centered on you."; return; }
    if (s.base && MODES[m].base && !lastPos) { $("err-lobby").textContent = "Turn on your location first. The safe base is placed where you stand."; return; }
    const noLoc = players.filter(p => !p.loc);
    if (noLoc.length && !confirm(`${noLoc.map(p => p.name).join(", ")} ${noLoc.length > 1 ? "haven't" : "hasn't"} turned on location yet. Start anyway?`)) return;
    const notReady = players.filter(p => !p.ready && p.id !== me.id);
    if (notReady.length && !confirm(`${notReady.map(p => p.name).join(", ")} ${notReady.length > 1 ? "aren't" : "isn't"} ready. Start anyway?`)) return;
    $("err-lobby").textContent = "";
    const ids = players.map(p => p.id), assign = assignRoles(m, ids, s), u = {};
    ids.forEach(id => { Object.entries(startFields(m, assign[id], s)).forEach(([k, v]) => { u[`players/${id}/${k}`] = v; }); });
    u.area = s.radius > 0 ? { lat: lastPos.lat, lng: lastPos.lng, r: s.radius } : null;
    u.base = s.base && MODES[m].base ? { lat: lastPos.lat, lng: lastPos.lng, r: CONFIG.BASE_R } : null;
    u.bombAt = m === "bomb" ? now() + (s.hide + rand(60, 150)) * 1000 : null;
    u["chat/hunters"] = null; u["chat/hiders"] = null; u.log = null; u.sos = null; u.trails = null; u.react = null;
    u.pausedAt = null; u.endedAt = null; u.endReason = null; u.event = null;
    u.status = "playing"; u.startedAt = serverTimestamp(); u.round = (game.round || 0) + 1;
    await update(gref(), u);
}
async function resetLobby() {
    if (!game || game.host !== me.id) return;
    const players = plist(game), m = curMode();
    const u = { status: "lobby", startedAt: null, pausedAt: null, endReason: null, event: null, log: null, sos: null, area: null, base: null, bombAt: null };
    if (game.status === "ended") {   /* add this round's points to the series scoreboard */
        const out = outcome(m, players, game), pts = scoresFor(m, players, out, game, game.endedAt);
        players.forEach(p => {
            const old = (game.scores || {})[p.id] || { pts: 0, games: 0, wins: 0 };
            u[`scores/${p.id}`] = { name: p.name, pts: old.pts + (pts[p.id] || 0), games: old.games + 1, wins: old.wins + (out.winners.has(p.id) ? 1 : 0) };
        });
    }
    players.forEach(p => { Object.entries(blankFields()).forEach(([k, v]) => { u[`players/${p.id}/${k}`] = v; }); u[`players/${p.id}/ready`] = false; });
    await update(gref(), u);
}
async function togglePause() {
    if (!game || game.host !== me.id || game.status !== "playing") return;
    if (!game.pausedAt) { await update(gref(), evt("The host paused the game.", { pausedAt: serverTimestamp() })); return; }
    const delta = now() - game.pausedAt, u = { pausedAt: null, startedAt: game.startedAt + delta };
    if (game.bombAt > 0) u.bombAt = game.bombAt + delta;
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
        geoSet("fuzz", pingSnapshot.filter(p => p.fr > 5).map(p => circle(p.lat, p.lng, p.fr)));
    } catch (e) { /* style still loading; style.load will redraw */ }
}
function ensureMap() {
    if (map) return;
    try {
        map = new maplibregl.Map({ container: "map", style: STYLES[styleKey].style, center: [0, 20], zoom: 2 });
        map.addControl(new maplibregl.NavigationControl({ showCompass: true }), "top-right");
        map.on("style.load", drawOverlays);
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
    pingTargets(m, mine, players).forEach(p => {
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
    update(gref(), { [`trails/${me.id}`]: { name: me.name, p: pts } });
}
function posAt(pts, t) {
    if (t <= pts[0][0]) return pts[0];
    for (let i = 1; i < pts.length; i++) {
        if (pts[i][0] >= t) { const a = pts[i - 1], b = pts[i], f = (t - a[0]) / ((b[0] - a[0]) || 1); return [t, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f]; }
    }
    return pts[pts.length - 1];
}
function startReplay() {
    destroyReplay();
    const tracks = Object.entries(game.trails || {}).map(([id, t]) => ({ id, name: t.name, emoji: (game.players[id] || {}).emoji, pts: t.p || [] })).filter(t => t.pts.length > 1);
    if (!tracks.length) { toast("No replay data for this game."); return; }
    $("replay-wrap").classList.remove("hidden");
    const all = tracks.flatMap(t => t.pts), dur = Math.max(...all.map(p => p[0]), 1);
    const lats = all.map(p => p[1]), lngs = all.map(p => p[2]);
    try {
        const rm = new maplibregl.Map({ container: "replay-map", style: STYLES[styleKey].style, bounds: [[Math.min(...lngs), Math.min(...lats)], [Math.max(...lngs), Math.max(...lats)]], fitBoundsOptions: { padding: 40, maxZoom: 18 } });
        replay = { map: rm, raf: 0, t: 0, dur, paused: false, tracks, markers: tracks.map(t => { const el = dotEl("ping replay", t); el.textContent = markerFace(t.name, t.emoji); return new maplibregl.Marker({ element: el }); }) };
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
        $("replay-time").textContent = `${fmt(t)} / ${fmt(replay.dur)}`;
        replay.raf = requestAnimationFrame(frame);
    };
    replay.raf = requestAnimationFrame(frame);
}
function destroyReplay() {
    if (replay) { cancelAnimationFrame(replay.raf); replay.markers.forEach(m => m.remove()); try { replay.map.remove(); } catch (e) { } replay = null; }
    $("replay-wrap").classList.add("hidden");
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
function recordStats(out, players) {
    const key = currentCode + "-" + game.round;
    if (statsRound === key) return;
    statsRound = key;
    const st = Object.assign({ games: 0, wins: 0, catches: 0, best: 0 }, loadStats());
    const mine = players.find(p => p.id === me.id); if (!mine) return;
    st.games++; if (out.winners.has(me.id)) st.wins++;
    st.catches += players.filter(p => p.caughtBy === me.id).length;
    if (mine.role !== "hunter" || mine.infected) {
        const secs = ((mine.caught && mine.caughtAt ? mine.caughtAt : (game.endedAt || now())) - game.startedAt) / 1000;
        if (secs > st.best) st.best = Math.round(secs);
    }
    localStorage.setItem("mh_stats", JSON.stringify(st));
}
function renderProfile() {
    setHtml($("emoji-grid"), [""].concat(EMOJIS).map(e => `<button class="emoji-btn${me.emoji === e ? " on" : ""}" data-emoji="${e}" type="button">${e || "Aa"}</button>`).join(""));
    const st = Object.assign({ games: 0, wins: 0, catches: 0, best: 0 }, loadStats());
    setHtml($("stats-list"), [["Games played", st.games], ["Wins", st.wins], ["Catches", st.catches], ["Longest survival", st.best ? fmt(st.best) : "none yet"]]
        .map(([k, v]) => `<li><span>${k}</span><span class="tag">${v}</span></li>`).join(""));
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
function tickDanger(players, mine) {
    const w = $("danger-warn");
    let msg = "";
    if (curMode() === "assassin" && !mine.caught && lastPos) {
        const t = now(), h = players.find(p => !p.caught && p.target === me.id && p.lat != null && !(p.cloakUntil && p.cloakUntil > t));
        if (h) {
            const d = dist(lastPos, h);
            if (d < 80) { msg = d < 30 ? "Danger! Whoever is hunting you is right next to you." : "Danger! Someone hunting you is within 80 m."; if (t >= nextDangerAt) { nextDangerAt = t + 20000; buzz([150, 80, 150]); beep([520, 390]); } }
        }
    }
    w.textContent = msg; w.classList.toggle("hidden", !msg);
}
function renderPowers(mine, elapsed) {
    const m = curMode(), s = S(), t = now(), alive = !mine.caught, show = (id, on, text, dis) => { const b = $(id); b.classList.toggle("hidden", !on); if (on) { b.textContent = text; b.disabled = !!dis; } };
    const pw = s.powers && hasPowers(m, mine);
    const cloaked = mine.cloakUntil && mine.cloakUntil > t, decoyed = mine.decoy && mine.decoy.until > t;
    show("btn-cloak", pw && (mine.cloaks > 0 || cloaked), cloaked ? "Cloaked" : `Cloak (${mine.cloaks})`, cloaked);
    show("btn-decoy", pw && (mine.decoys > 0 || decoyed), decoyed ? "Decoy active" : `Decoy (${mine.decoys})`, decoyed);
    show("btn-trap", mine.perk === "trapper" && alive, mine.trap ? "Trap set" : "Set trap here", !mine.traps);
    const wait = Math.ceil(((mine.scanReadyAt || 0) - t) / 1000);
    show("btn-scan", mine.role === "hunter" && alive && elapsed >= s.hide && (m === "classic" || m === "infection"), mine.scansLeft ? (wait > 0 ? `Scan in ${wait}s` : `Scan (${mine.scansLeft})`) : "No scans left", !mine.scansLeft || wait > 0);
    $("powers").classList.toggle("hidden", ["btn-cloak", "btn-decoy", "btn-trap", "btn-scan"].every(id => $(id).classList.contains("hidden")));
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
    if (!ready || !me.name || !currentCode) return;
    if (!game) { if (gameLoaded) return; showScreen("s-loading"); return; }
    const players = plist(game), mine = game.players[me.id];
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
    if (game.status === "lobby") renderLobby(players, mine, s);
    else if (game.status === "ended") renderEnd(players);
    else renderPlaying(players, mine, s);
}

function renderLobby(players, mine, s) {
    const m = modeOf(s), isHost = game.host === me.id;
    destroyMap(); destroyReplay(); lastRound = null; endingSent = false; releaseAwake(); startTracking();
    document.body.removeAttribute("data-role");
    ["req-overlay", "pause-overlay", "stun-overlay"].forEach(id => $(id).classList.add("hidden"));
    $("bounds-warn").classList.add("hidden");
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
    $("settings-hint").textContent = isHost ? (s.radius > 0 ? "The play area is centered on your location when you start." : "") : "Only the host can change the mode and settings.";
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

const CATCH_LABEL = { classic: "Catch", infection: "Infect", sardines: "Found them", assassin: "Got them" };
const REQ_TEXT = {
    pass: n => ["Take the bomb?", `${n} is passing you the bomb. Take it?`, "Take it", "No way"],
    sardines: n => ["Did they find you?", `${n} says they found you. Did they?`, "Yes, they found me", "No"],
    assassin: n => ["Were you taken out?", `${n} says they got you. Were you eliminated?`, "Yes, I'm out", "No"],
    infection: n => ["Were you caught?", `${n} says they caught you. Were you? You'll join their side.`, "Yes, I was caught", "No"],
    classic: n => ["Were you caught?", `${n} says they caught you. Were you caught?`, "Yes, I was caught", "No"]
};

function rowHtml(p, mine, m, s) {
    const shown = shownRole(m, p, mine);
    let cls, label;
    if (m === "assassin") { cls = p.caught ? "caught" : mine.target === p.id ? "target" : "player"; label = p.caught ? "Out" : mine.target === p.id ? "Your target" : "Alive"; }
    else if (m === "bomb") { cls = p.caught ? "caught" : p.bomb ? "bomb" : "player"; label = p.caught ? "Out" : p.bomb ? "Has the bomb" : "Alive"; }
    else { cls = shown + (p.caught ? " caught" : ""); label = roleName(m, shown); }
    if (p.id === me.id) label += " · You";
    const kind = rowKind(m, mine, p, s);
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
    const m = curMode(), isHost = game.host === me.id, teams = m === "classic" || m === "infection" || m === "sardines";
    const isHunter = mine.role === "hunter", key = teams ? mine.role : "player";
    showScreen("s-game");
    document.body.dataset.role = key;
    if (lastRound !== game.round) {
        lastRound = game.round; lastPing = -1; pingSnapshot = []; pingHist = {}; lastPingPos = {}; myTrail = []; trapHandled = new Set();
        endingSent = false; reqSeen = null; boundsWarned = false; radarSig = ""; feedHtml = ""; overlaySig = ""; sosSeen = new Set();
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
    const selfOut = !mine.caught && (m === "classic" || m === "infection" ? mine.role !== "hunter" : m === "assassin" || m === "bomb");
    $("btn-caught").classList.toggle("hidden", !selfOut);
    $("btn-caught").textContent = m === "classic" || m === "infection" ? "I got caught" : "I'm out";
    $("out-banner").classList.toggle("hidden", !mine.caught || m === "sardines");
    $("pause-overlay").classList.toggle("hidden", !game.pausedAt);
    checkBounds();

    /* confirmation prompt: someone says they caught / found / got you, or is passing you the bomb */
    const req = mine.catchRequest && !mine.caught ? mine.catchRequest : null;
    $("req-overlay").classList.toggle("hidden", !req);
    if (req) {
        const [title, text, yes, no] = (req.kind === "pass" ? REQ_TEXT.pass : REQ_TEXT[m] || REQ_TEXT.classic)(req.byName);
        $("req-title").textContent = title; $("req-text").textContent = text; $("btn-req-yes").textContent = yes; $("btn-req-no").textContent = no;
        if (reqSeen !== req.at) { reqSeen = req.at; buzz([200, 100, 200]); beep([660, 880]); notify("Manhunt", text); }
    }
    const stunLeft = Math.ceil(((mine.stunUntil || 0) - now()) / 1000);
    $("stun-overlay").classList.toggle("hidden", stunLeft <= 0);
    if (stunLeft > 0) $("stun-left").textContent = stunLeft;

    const elapsed = elapsedNow();
    if (!endingSent && !game.pausedAt) {
        if (isOver(m, players)) { endingSent = true; finishGame("allCaught"); }
        else if (s.duration > 0 && elapsed >= s.duration) { endingSent = true; finishGame("time"); }
    }
    tickBomb(mine); tickTraps(players, mine); tickMission(mine, elapsed); tickDanger(players, mine);
    $("time-left").textContent = s.duration > 0 ? `Game ends in ${fmt(s.duration - elapsed)}` : "";

    /* clock and pings */
    const receives = receivesPings(m, mine) && !mine.caught, warned = isWarned(m, mine, players);
    if (elapsed < s.hide) {
        $("clock-label").textContent = teams ? (isHunter ? (m === "sardines" ? "Sardines are hiding" : "Hiders are hiding") : "Time to hide") : "Spread out";
        $("clock-time").textContent = fmt(s.hide - elapsed);
        $("hide-wait").textContent = teams ? (isHunter ? "Stay put until the timer hits zero." : "Get out of sight. Nobody can see you yet.") : m === "bomb" ? "Spread out. The first ping and the bomb's fuse start when the timer ends." : "Spread out. Your first ping comes when the timer ends.";
        $("map-status").textContent = "";
        setPhase(elapsed / s.hide * 100, false);
    } else {
        const since = elapsed - s.hide, idx = Math.floor(since / s.ping);
        if (idx > lastPing) {
            lastPing = idx;
            if (receives) { takeSnapshot(players, mine, since); radarSig = ""; drawPings(); }
            if (receives || warned) {
                flashPing(); buzz(250); beep([880, 1100]);
                const msg = receives && warned ? "Ping! You can see your target, and your hunter can see you." : receives ? (pingSnapshot.length ? "Ping! Locations updated." : "Ping! No locations yet.") : m === "bomb" ? "Everyone just saw where you are!" : "Hunters just got a ping of your location. Move!";
                toast(msg); notify("Ping!", msg);
            }
        }
        $("clock-label").textContent = receives ? "Next ping in" : "Next ping in";
        $("clock-time").textContent = fmt(s.ping - (since % s.ping));
        $("hide-wait").textContent = "";
        setPhase((since % s.ping) / s.ping * 100, true);
        if (receives) {
            let txt = pingSnapshot.length ? `${pingSnapshot.length} location${pingSnapshot.length > 1 ? "s" : ""} pinged.` : "No locations in this ping.";
            if (pingSnapshot.length && lastPos) {
                const near = pingSnapshot.map(p => ({ p, d: dist(lastPos, p) })).sort((a, b) => a.d - b.d)[0], dir = `${fmtDist(near.d)} ${compass(bearing(lastPos, near.p))}`;
                txt += m === "assassin" ? ` Your target was ${dir} away.` : m === "bomb" ? ` The bomb was ${dir} away.` : ` Closest: ${near.p.name}, ${dir}.`;
            }
            if (s.fuzzy && pingSnapshot.some(p => p.fr > 5)) txt += " Pings are fuzzy for now, so look inside the red circles.";
            $("map-status").textContent = txt;
        } else $("map-status").textContent = warned ? "Others can see your position at each ping." : "";
    }
    const a = areaNow(), osig = JSON.stringify([a && Math.round(a.r), !!game.base, pingSnapshot.length]);
    if (osig !== overlaySig) { overlaySig = osig; drawOverlays(); }
    updateRadar(receives && elapsed >= s.hide);

    /* safe base status */
    const bs = $("base-status");
    if (game.base && (m === "classic" || m === "infection" || m === "sardines")) {
        bs.classList.remove("hidden");
        if (isHunter) bs.textContent = "Safe base (green circle): hiders standing in it can't be caught.";
        else {
            const left = Math.max(0, CONFIG.BASE_BUDGET - (mine.baseUsed || 0)), inside = lastPos && dist(lastPos, game.base) <= game.base.r;
            bs.textContent = inside ? `You're in the safe base. ${left}s of cover left.` : `Safe base (green circle): ${left}s of cover left in total.`;
        }
    } else bs.classList.add("hidden");

    renderPowers(mine, elapsed); renderSos(); renderFeed();
    $("team-title").textContent = teams ? (isHunter || mine.role === "spy" ? (mine.role === "spy" ? "Everyone" : "Players") : (m === "sardines" ? "Sardines" : "Hiders")) : "Players";
    setHtml($("team-list"), players.filter(p => visibleTo(m, p, mine)).map(p => rowHtml(p, mine, m, s)).join(""));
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
    else if (m === "assassin") { byBest("kills", "Most takedowns", "takedown"); if (out[0]) rows.push(["First out", `${out[0].name} · ${t(out[0])}`]); }
    else if (out[0]) { rows.push(["First to blow up", `${out[0].name} · ${t(out[0])}`]); const alive = players.filter(p => !p.caught); if (alive.length) rows.push(["Still standing", alive.map(p => p.name).join(", ")]); }
    return rows;
}

function renderEnd(players) {
    stopTracking(); releaseAwake(); showScreen("s-end");
    document.body.removeAttribute("data-role");
    ["req-overlay", "pause-overlay", "stun-overlay"].forEach(id => $(id).classList.add("hidden"));
    $("bounds-warn").classList.add("hidden");
    const m = curMode(), out = outcome(m, players, game), pts = scoresFor(m, players, out, game, game.endedAt);
    $("end-title").textContent = out.title; $("end-title").className = "end-title " + out.cls; $("end-sub").textContent = out.sub;
    setHtml($("end-awards"), awardRows(m, players).map(([k, v]) => `<li><span>${esc(k)}</span><span class="tag">${esc(v)}</span></li>`).join("") || `<li><span class="tag">No highlights this time.</span></li>`);
    setHtml($("end-list"), players.map(p => {
        const label = (m === "classic" || m === "infection" || m === "sardines") ? roleName(m, p.role) : p.caught ? "Out" : "Survived";
        const when = p.caught && p.caughtAt && game.startedAt ? ` · out at ${fmt((p.caughtAt - game.startedAt) / 1000)}` : "";
        return `<li class="${p.caught ? "caught" : out.winners.has(p.id) ? "player" : ""}"><span class="who">${avatarHtml(p.name, p.emoji)}${esc(p.name)}</span><span class="tag">${label}${when} · <span class="score-pts">+${pts[p.id] || 0}</span></span></li>`;
    }).join(""));
    $("btn-lobby").classList.toggle("hidden", game.host !== me.id);
    uploadTrail(); recordStats(out, players);
    if (confettiRound !== game.round) {
        confettiRound = game.round;
        confetti({ "win-hunters": ["#ff6b57", "#f2b134", "#e8eef2"], "win-hiders": ["#4fd18b", "#f2b134", "#e8eef2"], "win-spy": ["#b794ff", "#f2b134", "#e8eef2"], "win-amber": ["#f2b134", "#e8eef2", "#4aa3ff"] }[out.cls]);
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
on("btn-replay", "click", startReplay);
on("btn-replay-play", "click", () => { if (!replay) return; replay.paused = !replay.paused; $("btn-replay-play").textContent = replay.paused ? "Play" : "Pause"; });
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