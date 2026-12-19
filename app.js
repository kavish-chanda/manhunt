/* ===== Manhunt v2 — Firebase + MapLibre + hunter catching ===== */
import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, signInAnonymously } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getDatabase, ref, onValue, get, set, update, remove, runTransaction, serverTimestamp }
    from "https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js";
import { firebaseConfig } from "./firebase-config.js";

const CONFIG = {
    MAX_PLAYERS: 20,
    MIN_PLAYERS: 3,            // set to 1 while testing alone
    HIDE_SECONDS: 5 * 60,
    PING_SECONDS: 90,
    MAP_STYLE: "https://tiles.openfreemap.org/styles/liberty"
};

const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const fmt = s => { s = Math.max(0, Math.ceil(s)); return String(Math.floor(s / 60)).padStart(2, "0") + ":" + String(s % 60).padStart(2, "0"); };
const uid = () => Math.random().toString(36).slice(2, 10);
const ROLE_NAMES = { hunter: "Hunter", hider: "Hider", spy: "Spy" };
const ROLE_TEXT = {
    hunter: "Wait while the hiders hide. When the timer ends you get a ping of their locations every 1m30s. Tag them and tap Catch. One of your fellow 'hunters' is the spy, and you get one accusation.",
    hider: "You have 5 minutes to hide. Stay out of sight. Hunters see your location on the map every 1m30s.",
    spy: "You're a hider who looks like a hunter. Blend in with the hunters and avoid being accused. If you're never caught, you win."
};
function showScreen(id) { document.querySelectorAll(".screen").forEach(s => s.classList.toggle("active", s.id === id)); }
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1));[a[i], a[j]] = [a[j], a[i]]; } return a; }
let toastTimer;
function toast(msg) { const t = $("toast"); t.textContent = msg; t.classList.remove("hidden"); clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.add("hidden"), 4000); }

/* ---------- State ---------- */
const me = { id: null, name: localStorage.getItem("mh_name") || "" };
let currentCode = sessionStorage.getItem("mh_code") || null;
let game = null, gameLoaded = false, unwatch = null, serverOffset = 0, ready = false;
let leaving = false, endingSent = false, lastEventId = null, eventsSeeded = false;
let lastRound = null, lastSig = "";
const ackedRounds = new Set();
let db, auth;
const now = () => Date.now() + serverOffset;
const gref = () => ref(db, `games/${currentCode}`);
const plist = g => Object.entries(g.players || {}).map(([id, p]) => ({ id, ...p })).sort((a, b) => (a.joinedAt || 0) - (b.joinedAt || 0));

/* ---------- Boot ---------- */
async function init() {
    if (!firebaseConfig.apiKey || !firebaseConfig.databaseURL) {
        $("setup-msg").textContent = "Add your Firebase config to firebase-config.js. See the setup steps.";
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
    if (currentCode) watch(currentCode);
    route();
}

function watch(code) {
    if (unwatch) unwatch();
    gameLoaded = false; game = null; eventsSeeded = false; lastEventId = null;
    unwatch = onValue(ref(db, `games/${code}`), snap => {
        gameLoaded = true; game = snap.val();
        if (!game) { if (currentCode && !leaving) { exitGame("That game no longer exists."); } return; }
        game.players = game.players || {};
        render();
    });
}

function route() {
    if (!ready) return;
    if (!me.name) { showScreen("s-name"); return; }
    if (!currentCode) { $("hello-name").textContent = me.name; showScreen("s-home"); return; }
    render();
}

/* ---------- Actions ---------- */
function setName() {
    const v = $("in-name").value.trim();
    if (v.length < 2) { $("err-name").textContent = "Usernames need at least 2 characters."; return; }
    me.name = v; localStorage.setItem("mh_name", v); $("err-name").textContent = ""; route();
}
function newPlayer() { return { name: me.name, joinedAt: Date.now(), caught: false }; }
function enter(code) { currentCode = code; sessionStorage.setItem("mh_code", code); leaving = false; watch(code); route(); }

async function createGame() {
    const chars = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
    let code, tries = 0;
    do {
        code = Array.from({ length: 5 }, () => chars[Math.floor(Math.random() * chars.length)]).join("");
        tries++;
    } while ((await get(ref(db, `games/${code}`))).exists() && tries < 10);
    await set(ref(db, `games/${code}`), {
        host: me.id, status: "lobby", round: 0, createdAt: serverTimestamp(),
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
            if (cur === null) return null;                 // first pass may be empty; server data is retried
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
        const snap = await get(ref(db, `games/${code}`));
        const g = snap.val();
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
    stopTracking(); destroyMap();
    currentCode = null; game = null; gameLoaded = false; lastRound = null; lastSig = "";
    sessionStorage.removeItem("mh_code");
    if (msg) toast(msg);
    route();
}

async function startGame() {
    if (!game || game.host !== me.id) return;
    const ids = Object.keys(game.players);
    if (ids.length < CONFIG.MIN_PLAYERS) { $("err-lobby").textContent = `Need at least ${CONFIG.MIN_PLAYERS} players.`; return; }
    shuffle(ids);
    const hunterCount = Math.max(1, Math.floor(ids.length / 4));
    const u = {};
    ids.forEach((id, i) => {
        u[`players/${id}/role`] = i === 0 ? "spy" : i <= hunterCount ? "hunter" : "hider";
        u[`players/${id}/caught`] = false; u[`players/${id}/accused`] = false;
        u[`players/${id}/lat`] = null; u[`players/${id}/lng`] = null; u[`players/${id}/ts`] = null;
    });
    u.status = "playing"; u.startedAt = serverTimestamp(); u.round = (game.round || 0) + 1;
    u.endReason = null; u.event = null;
    await update(gref(), u);
}
async function resetLobby() {
    if (!game || game.host !== me.id) return;
    const u = { status: "lobby", startedAt: null, endReason: null, event: null };
    Object.keys(game.players).forEach(id => {
        u[`players/${id}/role`] = null; u[`players/${id}/caught`] = false; u[`players/${id}/accused`] = false;
        u[`players/${id}/lat`] = null; u[`players/${id}/lng`] = null;
    });
    await update(gref(), u);
}
async function endGame() { await update(gref(), { status: "ended", endReason: "host" }); }

async function selfCaught() {
    await update(gref(), { [`players/${me.id}/caught`]: true, event: { id: uid(), text: `${me.name} says they were caught.` } });
}
async function catchPlayer(id) {
    const p = game.players[id]; if (!p || p.caught) return;
    if (!confirm(`Mark ${p.name} as caught?`)) return;
    await update(gref(), { [`players/${id}/caught`]: true, event: { id: uid(), text: `${p.name} was caught.` } });
}
async function accuse(id) {
    const p = game.players[id], mine = game.players[me.id];
    if (!p || mine.accused) return;
    if (!confirm(`Accuse ${p.name} of being the spy? You only get one accusation.`)) return;
    const u = { [`players/${me.id}/accused`]: true };
    if (p.role === "spy") { u[`players/${id}/caught`] = true; u.event = { id: uid(), text: `The spy was ${p.name}. They're out!` }; }
    else u.event = { id: uid(), text: "A hunter made a wrong accusation." };
    await update(gref(), u);
}

/* ---------- Location + map ---------- */
let watchId = null, lastSave = 0, lastPos = null, centered = false;
let map = null, myMarker = null, pingMarkers = [], lastPing = -1, pingSnapshot = [];

function startTracking() {
    if (watchId !== null || !navigator.geolocation) return;
    watchId = navigator.geolocation.watchPosition(pos => {
        lastPos = { lat: pos.coords.latitude, lng: pos.coords.longitude };
        placeMe();
        if (map && !centered) { map.jumpTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); centered = true; }
        const mine = game && game.players[me.id];
        if (mine && mine.role !== "hunter" && game.status === "playing" && Date.now() - lastSave > 5000) {
            lastSave = Date.now();
            update(ref(db, `games/${currentCode}/players/${me.id}`), { lat: lastPos.lat, lng: lastPos.lng, ts: Date.now() });
        }
    }, () => { $("map-status").textContent = "Location blocked. Allow location access so the game can work."; },
        { enableHighAccuracy: true, maximumAge: 2000 });
}
function stopTracking() { if (watchId !== null) navigator.geolocation.clearWatch(watchId); watchId = null; centered = false; }

function ensureMap() {
    if (map) return;
    try {
        map = new maplibregl.Map({ container: "map", style: CONFIG.MAP_STYLE, center: [0, 20], zoom: 2 });
        map.addControl(new maplibregl.NavigationControl({ showCompass: true }), "top-right");
        $("map").classList.remove("hidden"); $("map-fallback").classList.add("hidden");
        placeMe();
        if (lastPos) { map.jumpTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); centered = true; }
    } catch (e) {
        map = null; $("map").classList.add("hidden");
        $("map-fallback").classList.remove("hidden");
        $("map-fallback").textContent = "The map couldn't load (your browser may not support WebGL).";
    }
}
function destroyMap() { pingMarkers.forEach(m => m.remove()); pingMarkers = []; if (myMarker) myMarker.remove(); myMarker = null; if (map) map.remove(); map = null; centered = false; }
function placeMe() {
    if (!map || !lastPos) return;
    if (!myMarker) { const el = document.createElement("div"); el.className = "dot me"; myMarker = new maplibregl.Marker({ element: el }); }
    myMarker.setLngLat([lastPos.lng, lastPos.lat]).addTo(map);
}
function drawPings() {
    pingMarkers.forEach(m => m.remove()); pingMarkers = [];
    if (!map) return;
    pingSnapshot.forEach(p => {
        const el = document.createElement("div"); el.className = "dot ping"; el.textContent = p.name[0].toUpperCase(); el.title = p.name;
        pingMarkers.push(new maplibregl.Marker({ element: el }).setLngLat([p.lng, p.lat]).addTo(map));
    });
}

/* ---------- Rendering ---------- */
function shownRole(p, viewer) {
    if (p.caught && p.role === "spy") return "spy";
    if (viewer.role === "spy") return p.role;
    if (p.role === "spy") return viewer.role === "hunter" ? "hunter" : "hider";
    return p.role;
}

function render() {
    if (!ready || !me.name || !currentCode) return;
    if (!game) { if (gameLoaded) return; showScreen("s-loading"); return; }
    const players = plist(game);
    const mine = game.players[me.id];
    if (!mine) { if (!leaving) exitGame("You were removed from the game."); return; }

    /* toast for game events */
    if (game.event) {
        if (eventsSeeded && game.event.id !== lastEventId) toast(game.event.text);
        lastEventId = game.event.id;
    }
    eventsSeeded = true;

    if (game.status === "lobby") {
        stopTracking(); destroyMap(); lastRound = null; endingSent = false;
        showScreen("s-lobby");
        $("lobby-code").textContent = currentCode;
        $("lobby-count").textContent = `${players.length}/${CONFIG.MAX_PLAYERS}`;
        const sig = "L" + JSON.stringify(players.map(p => [p.id, p.name])) + game.host;
        if (sig !== lastSig) {
            lastSig = sig;
            $("lobby-list").innerHTML = players.map(p =>
                `<li><span>${esc(p.name)}</span><span class="tag">${[p.id === game.host ? "Host" : "", p.id === me.id ? "You" : ""].filter(Boolean).join(" · ")}</span></li>`).join("");
        }
        const isHost = game.host === me.id;
        $("btn-start").classList.toggle("hidden", !isHost);
        $("btn-start").disabled = players.length < CONFIG.MIN_PLAYERS;
        $("lobby-hint").textContent = isHost
            ? (players.length < CONFIG.MIN_PLAYERS ? `Waiting for players. You need at least ${CONFIG.MIN_PLAYERS}.` : "Start whenever everyone has joined.")
            : "Waiting for the host to start.";
        return;
    }

    if (game.status === "ended") { renderEnd(players, mine); return; }

    /* playing */
    showScreen("s-game");
    const isHunter = mine.role === "hunter";
    if (lastRound !== game.round) {
        lastRound = game.round; lastPing = -1; pingSnapshot = []; endingSent = false; lastSig = "";
        destroyMap(); ensureMap(); startTracking();
    }
    if (!ackedRounds.has(game.round)) {
        $("role-reveal").classList.remove("hidden");
        $("reveal-role").textContent = ROLE_NAMES[mine.role];
        $("reveal-role").className = "reveal-role " + mine.role;
        $("reveal-text").textContent = ROLE_TEXT[mine.role];
        $("overlay").classList.remove("hidden");
    }
    $("role-chip").textContent = ROLE_NAMES[mine.role];
    $("role-chip").className = "role-chip " + mine.role;
    $("btn-end").classList.toggle("hidden", game.host !== me.id);
    $("btn-caught").classList.toggle("hidden", isHunter);
    $("btn-caught").disabled = !!mine.caught;

    /* win check: everyone who isn't a hunter is caught */
    const runners = players.filter(p => p.role !== "hunter");
    if (!endingSent && runners.length && runners.every(p => p.caught)) {
        endingSent = true; update(gref(), { status: "ended", endReason: "allCaught" });
    }

    /* clock */
    const elapsed = (now() - game.startedAt) / 1000;
    if (elapsed < CONFIG.HIDE_SECONDS) {
        $("clock-label").textContent = isHunter ? "Hiders are hiding" : "Time to hide";
        $("clock-time").textContent = fmt(CONFIG.HIDE_SECONDS - elapsed);
        $("hide-wait").textContent = isHunter ? "Stay put until the timer hits zero." : "Get out of sight. Hunters can't see you yet.";
        $("map-status").textContent = "";
    } else {
        const since = elapsed - CONFIG.HIDE_SECONDS;
        const idx = Math.floor(since / CONFIG.PING_SECONDS);
        if (isHunter && idx > lastPing) {
            lastPing = idx;
            pingSnapshot = players.filter(p => p.role !== "hunter" && !p.caught && p.lat != null);
            drawPings();
            if (idx >= 0) toast(pingSnapshot.length ? "Ping! Hider locations updated." : "Ping! No locations yet.");
        }
        $("clock-label").textContent = isHunter ? "Next ping in" : "Hunters' next ping in";
        $("clock-time").textContent = fmt(CONFIG.PING_SECONDS - (since % CONFIG.PING_SECONDS));
        $("hide-wait").textContent = "";
        $("map-status").textContent = isHunter
            ? (pingSnapshot.length ? `${pingSnapshot.length} location${pingSnapshot.length > 1 ? "s" : ""} pinged.` : "No locations in this ping.")
            : "Hunters see your position at each ping.";
    }

    /* player list (re-render only when something changed, so buttons stay clickable) */
    const sig = "G" + game.round + JSON.stringify(players.map(p => [p.id, p.role, p.caught, p.accused]));
    if (sig !== lastSig) {
        lastSig = sig;
        $("team-title").textContent = isHunter ? "Players" : mine.role === "spy" ? "Everyone" : "Hiders";
        $("team-list").innerHTML = players.map(p => {
            const shown = shownRole(p, mine);
            if (mine.role === "hider" && shown !== "hider") return "";
            let act = "";
            if (isHunter && !p.caught) {
                if (shown === "hider") act = `<button class="mini" data-act="catch" data-id="${p.id}">Catch</button>`;
                else if (shown === "hunter" && p.id !== me.id && !mine.accused) act = `<button class="mini danger" data-act="accuse" data-id="${p.id}">Accuse spy</button>`;
            }
            return `<li class="${shown}${p.caught ? " caught" : ""}"><span>${esc(p.name)}</span><span class="actions"><span class="tag">${ROLE_NAMES[shown]}${p.id === me.id ? " · You" : ""}</span>${act}</span></li>`;
        }).join("");
    }
}

function renderEnd(players, mine) {
    stopTracking(); showScreen("s-end"); lastSig = "";
    const spy = players.find(p => p.role === "spy");
    const hidersLeft = players.some(p => p.role === "hider" && !p.caught);
    let title;
    if (game.endReason === "allCaught") title = "Hunters win";
    else title = spy && !spy.caught ? "The spy wins" : (hidersLeft ? "Hiders win" : "Hunters win");
    $("end-title").textContent = title;
    $("end-sub").textContent = spy ? `The spy was ${spy.name}${spy.caught ? " and got caught." : " and was never caught."}` : "";
    $("end-list").innerHTML = players.map(p =>
        `<li class="${p.role}${p.caught ? " caught" : ""}"><span>${esc(p.name)}</span><span class="tag">${ROLE_NAMES[p.role] || ""}</span></li>`).join("");
    $("btn-lobby").classList.toggle("hidden", game.host !== me.id);
}

/* ---------- Wire up ---------- */
$("btn-name").onclick = setName;
$("in-name").addEventListener("keydown", e => { if (e.key === "Enter") setName(); });
$("btn-create").onclick = createGame;
$("btn-join").onclick = joinGame;
$("in-code").addEventListener("keydown", e => { if (e.key === "Enter") joinGame(); });
$("btn-rename").onclick = () => { me.name = ""; $("in-name").value = localStorage.getItem("mh_name") || ""; route(); };
$("btn-leave").onclick = leave;
$("btn-again").onclick = leave;
$("btn-start").onclick = startGame;
$("btn-lobby").onclick = resetLobby;
$("btn-caught").onclick = selfCaught;
$("btn-end").onclick = endGame;
$("btn-copy").onclick = () => { navigator.clipboard && navigator.clipboard.writeText(currentCode); $("btn-copy").textContent = "Copied"; setTimeout(() => $("btn-copy").textContent = "Copy code", 1200); };
$("btn-rules").onclick = () => { $("role-reveal").classList.add("hidden"); $("overlay").classList.remove("hidden"); };
$("btn-overlay-ok").onclick = () => { if (game && game.round) ackedRounds.add(game.round); $("overlay").classList.add("hidden"); };
$("team-list").addEventListener("click", e => {
    const b = e.target.closest("button[data-act]"); if (!b) return;
    if (b.dataset.act === "catch") catchPlayer(b.dataset.id); else accuse(b.dataset.id);
});

setInterval(() => { if (game && currentCode && game.status === "playing") render(); }, 500);
$("in-name").value = me.name;
init();