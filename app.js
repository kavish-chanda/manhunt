/* ===== Manhunt v5 — Firebase + MapLibre ===== */
import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, signInAnonymously } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getDatabase, ref, onValue, get, set, update, remove, runTransaction, serverTimestamp, push, query, limitToLast }
    from "https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js";
import { firebaseConfig } from "./firebase-config.js";

const CONFIG = {
    MAX_PLAYERS: 20,
    MIN_PLAYERS: 3,            // set to 1 while testing alone
    MAP_STYLE: "https://tiles.openfreemap.org/styles/liberty"
};
const DEFAULTS = { hide: 300, ping: 90, duration: 0, radius: 0, hunters: 0, spy: 1 };   // seconds / meters / counts
const SETTING_KEYS = ["hide", "ping", "duration", "radius", "hunters", "spy"];
const PRESETS = {
    quick: { hide: 180, ping: 60, duration: 900 },
    standard: { hide: 300, ping: 90, duration: 1800 },
    marathon: { hide: 600, ping: 120, duration: 0 }
};
const CHIPS = {
    all: ["Good game!", "Rematch?", "Where is everyone?"],
    hunters: ["On my way", "Spotted one!", "Need backup", "Which way?"],
    hiders: ["Stay low", "They're close", "Moving now", "Great spot here"]
};
const reducedMotion = matchMedia("(prefers-reduced-motion: reduce)").matches;

const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const fmt = s => { s = Math.max(0, Math.ceil(s)); return String(Math.floor(s / 60)).padStart(2, "0") + ":" + String(s % 60).padStart(2, "0"); };
const fmtLen = s => s % 60 === 0 ? (s / 60) + (s === 60 ? " minute" : " minutes") : s + " seconds";
const fmtDist = m => m < 1000 ? Math.round(m) + " m" : (m / 1000).toFixed(1) + " km";
const uid = () => Math.random().toString(36).slice(2, 10);
const buzz = p => { try { navigator.vibrate && navigator.vibrate(p); } catch (e) { } };
const initial = name => Array.from(name)[0].toUpperCase();
const color = name => { let h = 0; for (const c of name) h = (h * 31 + c.charCodeAt(0)) % 360; return `hsl(${h} 65% 58%)`; };
const avatar = name => `<span class="avatar" style="background:${color(name)}">${esc(initial(name))}</span>`;
const ROLE_NAMES = { hunter: "Hunter", hider: "Hider", spy: "Spy" };
function roleText(role, s) {
    if (role === "hunter") return "Wait while the hiders hide. When the timer ends you get a ping of their locations. Tag a hider, then tap Catch and they confirm." +
        (s.spy ? " One of your fellow 'hunters' is the spy, and you get one accusation." : "");
    if (role === "hider") return "Get out of sight before the timer ends. Hunters see your location at every ping, and you get a warning each time.";
    return "You're a hider who looks like a hunter. Blend in with the hunters and avoid being accused. If you're never caught, you win.";
}
function showScreen(id) { document.querySelectorAll(".screen").forEach(s => s.classList.toggle("active", s.id === id)); }
function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1));[a[i], a[j]] = [a[j], a[i]]; } return a; }
let toastTimer;
function toast(msg) { const t = $("toast"); t.textContent = msg; t.classList.remove("hidden"); clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.add("hidden"), 4000); }
function dist(a, b) {
    const R = 6371000, rad = x => x * Math.PI / 180, dLa = rad(b.lat - a.lat), dLo = rad(b.lng - a.lng);
    const h = Math.sin(dLa / 2) ** 2 + Math.cos(rad(a.lat)) * Math.cos(rad(b.lat)) * Math.sin(dLo / 2) ** 2;
    return 2 * R * Math.asin(Math.sqrt(h));
}
function bearing(a, b) {
    const rad = x => x * Math.PI / 180;
    const y = Math.sin(rad(b.lng - a.lng)) * Math.cos(rad(b.lat));
    const x = Math.cos(rad(a.lat)) * Math.sin(rad(b.lat)) - Math.sin(rad(a.lat)) * Math.cos(rad(b.lat)) * Math.cos(rad(b.lng - a.lng));
    return (Math.atan2(y, x) * 180 / Math.PI + 360) % 360;
}
const compass = d => ["N", "NE", "E", "SE", "S", "SW", "W", "NW"][Math.round(d / 45) % 8];
function circle(lat, lng, r) {
    const pts = [], d = r / 6371000, la = lat * Math.PI / 180, lo = lng * Math.PI / 180;
    for (let i = 0; i <= 64; i++) {
        const b = i / 64 * 2 * Math.PI;
        const la2 = Math.asin(Math.sin(la) * Math.cos(d) + Math.cos(la) * Math.sin(d) * Math.cos(b));
        const lo2 = lo + Math.atan2(Math.sin(b) * Math.sin(d) * Math.cos(la), Math.cos(d) - Math.sin(la) * Math.sin(la2));
        pts.push([lo2 * 180 / Math.PI, la2 * 180 / Math.PI]);
    }
    return { type: "Feature", geometry: { type: "Polygon", coordinates: [pts] } };
}

/* ---------- Sound + visual effects ---------- */
let audioCtx = null, soundOn = localStorage.getItem("mh_sound") !== "off";
function unlockAudio() { try { audioCtx = audioCtx || new (window.AudioContext || window.webkitAudioContext)(); audioCtx.resume(); } catch (e) { } }
document.addEventListener("pointerdown", unlockAudio, { once: true });
function beep(freqs = [880], dur = 0.16) {
    if (!soundOn || !audioCtx) return;
    try {
        freqs.forEach((f, i) => {
            const o = audioCtx.createOscillator(), g = audioCtx.createGain(), t = audioCtx.currentTime + i * (dur + 0.05);
            o.frequency.value = f; g.gain.value = 0.15; o.connect(g); g.connect(audioCtx.destination); o.start(t); o.stop(t + dur);
        });
    } catch (e) { }
}
function renderSoundBtn() { $("btn-sound").textContent = "Sound: " + (soundOn ? "on" : "off"); }
function flashPing() {
    const f = $("ping-flash"); f.classList.remove("go"); void f.offsetWidth; f.classList.add("go");
}
function confetti(colors) {
    if (reducedMotion) return;
    const cv = $("confetti"), ctx = cv.getContext("2d");
    cv.width = innerWidth; cv.height = innerHeight; cv.classList.remove("hidden");
    const ps = Array.from({ length: 110 }, () => ({
        x: Math.random() * cv.width, y: -20 - Math.random() * cv.height * 0.5, r: 4 + Math.random() * 5,
        c: colors[Math.floor(Math.random() * colors.length)], vx: (Math.random() - 0.5) * 2, vy: 2 + Math.random() * 3,
        rot: Math.random() * 6, vr: (Math.random() - 0.5) * 0.3
    }));
    const t0 = performance.now();
    (function frame(t) {
        ctx.clearRect(0, 0, cv.width, cv.height);
        ps.forEach(p => {
            p.x += p.vx; p.y += p.vy; p.rot += p.vr;
            ctx.save(); ctx.translate(p.x, p.y); ctx.rotate(p.rot); ctx.fillStyle = p.c; ctx.fillRect(-p.r, -p.r / 2, p.r * 2, p.r); ctx.restore();
        });
        if (t - t0 < 3800) requestAnimationFrame(frame);
        else { ctx.clearRect(0, 0, cv.width, cv.height); cv.classList.add("hidden"); }
    })(t0);
}

/* ---------- State ---------- */
const me = { id: null, name: localStorage.getItem("mh_name") || "" };
let currentCode = localStorage.getItem("mh_code") || null;
const joinParam = (new URLSearchParams(location.search).get("join") || "").toUpperCase().slice(0, 5);
let landing = !currentCode && !joinParam;
let game = null, gameLoaded = false, unwatch = null, serverOffset = 0, ready = false;
let leaving = false, endingSent = false, lastEventId = null, eventsSeeded = false;
let lastRound = null, lastSig = "", reqSeen = null, boundsWarned = false;
let coverRound = null, confettiRound = null, feedHtml = "", radarSig = "";
const ackedRounds = new Set();
let db, auth;
const now = () => Date.now() + serverOffset;
const gref = () => ref(db, `games/${currentCode}`);
const plist = g => Object.entries(g.players || {}).map(([id, p]) => ({ id, ...p })).sort((a, b) => (a.joinedAt || 0) - (b.joinedAt || 0));
const S = () => Object.assign({}, DEFAULTS, game && game.settings);
/* game event: shows a toast to everyone and is added to the activity feed */
function evt(text, u = {}) { const id = uid(); u.event = { id, text }; u[`log/${id}`] = { text, at: serverTimestamp() }; return u; }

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
    if (currentCode) watch(currentCode);
    route();
}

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

/* ---------- Game actions ---------- */
function setName() {
    const v = $("in-name").value.trim();
    if (v.length < 2) { $("err-name").textContent = "Usernames need at least 2 characters."; return; }
    me.name = v; localStorage.setItem("mh_name", v); $("err-name").textContent = ""; route();
}
const newPlayer = () => ({ name: me.name, joinedAt: Date.now(), caught: false, loc: !!lastPos });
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
    stopTracking(); destroyMap(); releaseAwake(); closeAllChat();
    document.body.removeAttribute("data-role");
    currentCode = null; game = null; gameLoaded = false; lastRound = null; lastSig = ""; landing = true;
    localStorage.removeItem("mh_code");
    if (msg) toast(msg);
    route();
}

async function changeSetting(key, value) {
    if (!game || game.host !== me.id || game.status !== "lobby") return;
    await update(gref(), { [`settings/${key}`]: Number(value) });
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

async function shareText(title, text, url) {
    if (navigator.share) {
        try { await navigator.share({ title, text, url }); } catch (e) { /* cancelled */ }
    } else {
        try { await navigator.clipboard.writeText(`${text}\n${url}`); toast("Copied to your clipboard."); } catch (e) { toast(url); }
    }
}
const inviteUrl = () => `${location.origin}${location.pathname}?join=${currentCode}`;
const shareInvite = () => shareText("Manhunt", `Join my Manhunt game! Code: ${currentCode}`, inviteUrl());

async function startGame() {
    if (!game || game.host !== me.id) return;
    const players = plist(game), s = S();
    if (players.length < CONFIG.MIN_PLAYERS) { $("err-lobby").textContent = `Need at least ${CONFIG.MIN_PLAYERS} players.`; return; }
    if (s.radius > 0 && !lastPos) { $("err-lobby").textContent = "Turn on your location first. The play area is centered on you."; return; }
    const noLoc = players.filter(p => !p.loc);
    if (noLoc.length && !confirm(`${noLoc.map(p => p.name).join(", ")} ${noLoc.length > 1 ? "haven't" : "hasn't"} turned on location yet. Start anyway?`)) return;
    $("err-lobby").textContent = "";
    const ids = shuffle(players.map(p => p.id)), n = ids.length;
    const useSpy = s.spy === 1;
    let hunterCount = s.hunters > 0 ? s.hunters : Math.max(1, Math.floor(n / 4));
    hunterCount = Math.max(1, Math.min(hunterCount, n - (useSpy ? 1 : 0) - 1));
    const u = {};
    ids.forEach((id, i) => {
        const role = useSpy && i === 0 ? "spy" : i < (useSpy ? 1 : 0) + hunterCount ? "hunter" : "hider";
        u[`players/${id}/role`] = role;
        u[`players/${id}/caught`] = false; u[`players/${id}/caughtAt`] = null; u[`players/${id}/caughtBy`] = null;
        u[`players/${id}/accused`] = false; u[`players/${id}/catchRequest`] = null;
        u[`players/${id}/lat`] = null; u[`players/${id}/lng`] = null; u[`players/${id}/ts`] = null;
    });
    u.area = s.radius > 0 ? { lat: lastPos.lat, lng: lastPos.lng, r: s.radius } : null;
    u["chat/hunters"] = null; u["chat/hiders"] = null; u.log = null;
    u.status = "playing"; u.startedAt = serverTimestamp(); u.round = (game.round || 0) + 1;
    u.endReason = null; u.event = null;
    await update(gref(), u);
}
async function resetLobby() {
    if (!game || game.host !== me.id) return;
    const u = { status: "lobby", startedAt: null, endReason: null, event: null, log: null, area: null };
    Object.keys(game.players).forEach(id => {
        u[`players/${id}/role`] = null; u[`players/${id}/caught`] = false; u[`players/${id}/caughtAt`] = null; u[`players/${id}/caughtBy`] = null;
        u[`players/${id}/accused`] = false; u[`players/${id}/catchRequest`] = null; u[`players/${id}/lat`] = null; u[`players/${id}/lng`] = null;
    });
    await update(gref(), u);
}
async function endGame() { if (confirm("End the game for everyone?")) await update(gref(), { status: "ended", endReason: "host" }); }

/* ---- catching: the hider confirms; accusations resolve automatically ---- */
async function selfCaught() {
    if (!confirm("Tell everyone you were caught?")) return;
    await update(gref(), evt(`${me.name} says they were caught.`, { [`players/${me.id}/caught`]: true, [`players/${me.id}/caughtAt`]: serverTimestamp() }));
}
async function catchPlayer(id) {
    const p = game.players[id], mine = game.players[me.id];
    if (!p || p.caught || p.catchRequest) return;
    await update(gref(), { [`players/${id}/catchRequest`]: { by: me.id, byName: mine.name, at: Date.now() } });
    toast(`Asked ${p.name} to confirm.`);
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
async function respondRequest(accept) {
    const mine = game.players[me.id], req = mine && mine.catchRequest;
    if (!req) return;
    const u = { [`players/${me.id}/catchRequest`]: null };
    if (accept) {
        u[`players/${me.id}/caught`] = true; u[`players/${me.id}/caughtAt`] = serverTimestamp(); u[`players/${me.id}/caughtBy`] = req.by;
        await update(gref(), evt(`${mine.name} was caught by ${req.byName}.`, u));
    } else await update(gref(), evt(`${mine.name} says they weren't caught.`, u));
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
function onPosErr(e) {
    if (e.code === 1) setLoc("denied");
    else if (!lastPos) setLoc("unavailable");
}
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
function checkBounds() {
    const a = game && game.status === "playing" && game.area;
    if (!a || !lastPos) { $("bounds-warn").classList.add("hidden"); return; }
    const out = dist(lastPos, a) > a.r;
    $("bounds-warn").classList.toggle("hidden", !out);
    if (out && !boundsWarned) { boundsWarned = true; toast("You left the play area."); buzz(300); beep([440, 330]); }
    if (!out) boundsWarned = false;
}
function pushLocation() {
    if (!game || game.status !== "playing" || !lastPos) return;
    const mine = game.players[me.id];
    if (!mine || mine.role === "hunter" || mine.caught) return;
    update(ref(db, `games/${currentCode}/players/${me.id}`), { lat: lastPos.lat, lng: lastPos.lng, ts: Date.now() });
}
setInterval(pushLocation, 5000);

/* keep the screen on during a game */
let wakeLock = null;
async function keepAwake() {
    try { if ("wakeLock" in navigator && !wakeLock) { wakeLock = await navigator.wakeLock.request("screen"); wakeLock.addEventListener("release", () => { wakeLock = null; }); } } catch (e) { }
}
function releaseAwake() { try { if (wakeLock) wakeLock.release(); } catch (e) { } wakeLock = null; }
document.addEventListener("visibilitychange", () => { if (document.visibilityState === "visible" && game && game.status === "playing") keepAwake(); });

/* ---------- Map + radar ---------- */
let map = null, myMarker = null, pingMarkers = [], lastPing = -1, pingSnapshot = [], pingHist = {}, lastPingPos = {};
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
    pingSnapshot.forEach(p => {   /* faded dots show where each hider was at earlier pings */
        (pingHist[p.id] || []).forEach((pt, i) => {
            const el = document.createElement("div"); el.className = "dot trail"; el.style.background = color(p.name); el.style.opacity = String(0.25 + 0.15 * i);
            pingMarkers.push(new maplibregl.Marker({ element: el }).setLngLat([pt.lng, pt.lat]).addTo(map));
        });
    });
    pingSnapshot.forEach(p => {
        const el = document.createElement("div"); el.className = "dot ping"; el.style.background = color(p.name); el.textContent = initial(p.name); el.title = p.name;
        pingMarkers.push(new maplibregl.Marker({ element: el }).setLngLat([p.lng, p.lat]).addTo(map));
    });
}
function recordPing(snapshot) {
    snapshot.forEach(p => {
        if (lastPingPos[p.id]) pingHist[p.id] = (pingHist[p.id] || []).concat([lastPingPos[p.id]]).slice(-3);
        lastPingPos[p.id] = { lat: p.lat, lng: p.lng };
    });
}
function drawArea() {
    if (!map || !game || !game.area) return;
    const a = game.area;
    const go = () => {
        const data = circle(a.lat, a.lng, a.r);
        if (map.getSource("area")) map.getSource("area").setData(data);
        else {
            map.addSource("area", { type: "geojson", data });
            map.addLayer({ id: "area-fill", type: "fill", source: "area", paint: { "fill-color": "#f2b134", "fill-opacity": 0.08 } });
            map.addLayer({ id: "area-line", type: "line", source: "area", paint: { "line-color": "#f2b134", "line-width": 3, "line-dasharray": [2, 2] } });
        }
    };
    if (map.isStyleLoaded()) go(); else map.once("load", go);
}
if (reducedMotion) { const sw = $("radar-sweep"); if (sw) sw.remove(); }
function updateRadar(show) {
    $("radar-wrap").classList.toggle("hidden", !show);
    if (!show) return;
    const sig = (lastPos ? lastPos.lat.toFixed(5) + lastPos.lng.toFixed(5) : "") + "|" + pingSnapshot.map(p => p.id + p.lat + p.lng).join();
    if (sig === radarSig) return;
    radarSig = sig;
    if (!lastPos || !pingSnapshot.length) {
        $("radar-dots").innerHTML = "";
        $("radar-scale").textContent = lastPos ? "Hiders show up here after each ping." : "Turn on location to use the radar.";
        return;
    }
    const ds = pingSnapshot.map(p => ({ p, d: dist(lastPos, p), b: bearing(lastPos, p) }));
    const far = Math.max(...ds.map(x => x.d));
    const range = [50, 100, 200, 300, 500, 1000, 2000, 5000, 20000].find(r => r >= far * 1.1) || far * 1.1;
    $("radar-dots").innerHTML = ds.map(x => {
        const r = Math.min(x.d / range, 1) * 99, a = x.b * Math.PI / 180;
        const cx = (r * Math.sin(a)).toFixed(1), cy = (-r * Math.cos(a)).toFixed(1);
        return `<g><circle cx="${cx}" cy="${cy}" r="7.5" fill="${color(x.p.name)}" stroke="#fff" stroke-width="1.5"/><text x="${cx}" y="${(+cy + 2.8).toFixed(1)}" text-anchor="middle" font-size="8" font-weight="700" fill="#101c26">${esc(initial(x.p.name))}</text></g>`;
    }).join("");
    $("radar-scale").textContent = `Each ring is ${fmtDist(range / 3)}. North is up.`;
}

/* ---------- Chat ---------- */
const CHAT_NAMES = { all: "Everyone", hunters: "Hunters", hiders: "Hiders" };
const chatSubs = {}, chatData = {}, lastRead = {};
let chatOpen = false, chatTab = "all", lastSent = 0;
function wantedChannels(mine) {
    if (game && game.status === "playing" && mine) {
        if (mine.role === "hunter") return ["all", "hunters"];
        if (mine.role === "hider") return ["all", "hiders"];
        if (mine.role === "spy") return ["all", "hunters", "hiders"];
    }
    return ["all"];
}
function syncChat(mine) {
    const want = wantedChannels(mine);
    Object.keys(chatSubs).forEach(ch => { if (!want.includes(ch)) { chatSubs[ch](); delete chatSubs[ch]; delete chatData[ch]; delete lastRead[ch]; } });
    want.forEach(ch => {
        if (chatSubs[ch]) return;
        const q = query(ref(db, `games/${currentCode}/chat/${ch}`), limitToLast(50));
        chatSubs[ch] = onValue(q, snap => {
            const arr = []; snap.forEach(c => { arr.push(c.val()); });
            const before = (chatData[ch] || []).length;
            chatData[ch] = arr;
            if (lastRead[ch] === undefined) lastRead[ch] = arr.length ? Math.max(...arr.map(m => m.at || 0)) : 0;
            else if (arr.length > before && arr[arr.length - 1].uid !== me.id && !(chatOpen && ch === chatTab)) beep([660], 0.1);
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
function renderChat() {
    if (!chatOpen) return;
    $("chat-tabs").innerHTML = Object.keys(chatSubs).map(ch =>
        `<button class="mini tab${ch === chatTab ? " active" : ""}" data-ch="${ch}" type="button">${CHAT_NAMES[ch]}${ch !== chatTab && unread(ch) ? '<span class="dot-n"></span>' : ""}</button>`).join("");
    const msgs = chatData[chatTab] || [];
    $("chat-log").innerHTML = msgs.length
        ? msgs.map(m => `<div class="msg${m.uid === me.id ? " mine" : ""}"><span class="who">${avatar(m.name)}${esc(m.name)}</span>${esc(m.text)}</div>`).join("")
        : `<div class="empty-chat">No messages yet.</div>`;
    $("chat-log").scrollTop = $("chat-log").scrollHeight;
    $("chat-chips").innerHTML = (CHIPS[chatTab] || []).map(t => `<button class="mini chip" data-chip="${esc(t)}" type="button">${esc(t)}</button>`).join("");
}
function openChat() { chatOpen = true; markRead(chatTab); $("chat").classList.remove("hidden"); renderChat(); renderChatBadge(); }
function closeChat() { chatOpen = false; $("chat").classList.add("hidden"); renderChatBadge(); }
function sendText(text) {
    text = text.trim();
    if (!text || !currentCode || Date.now() - lastSent < 700) return;
    lastSent = Date.now();
    push(ref(db, `games/${currentCode}/chat/${chatTab}`), { uid: me.id, name: me.name, text: text.slice(0, 200), at: serverTimestamp() });
}
function sendChat() { const t = $("chat-input").value; $("chat-input").value = ""; sendText(t); }

/* ---------- Rendering ---------- */
function shownRole(p, viewer) {
    if (p.caught && p.role === "spy") return "spy";
    if (viewer.role === "spy") return p.role;
    if (p.role === "spy") return viewer.role === "hunter" ? "hunter" : "hider";
    return p.role;
}
function winnerOf(players) {
    const spy = players.find(p => p.role === "spy");
    if (game.endReason === "allCaught") return "hunters";
    if (spy && !spy.caught) return "spy";
    return players.some(p => p.role === "hider" && !p.caught) ? "hiders" : "hunters";
}
const WIN_TITLES = { hunters: "Hunters win", hiders: "Hiders win", spy: "The spy wins" };
function setPhase(pct, pinging) {
    const bar = $("phase-bar"); bar.classList.toggle("pinging", pinging);
    bar.firstElementChild.style.width = Math.max(0, Math.min(100, pct)) + "%";
}
function renderFeed() {
    const entries = Object.values(game.log || {}).sort((a, b) => (a.at || 0) - (b.at || 0)).slice(-6).reverse();
    const html = entries.map(e => `<li><span class="tag">${fmt(((e.at || game.startedAt) - game.startedAt) / 1000)}</span> ${esc(e.text)}</li>`).join("");
    if (html !== feedHtml) { feedHtml = html; $("feed").innerHTML = html; }
    $("feed-title").classList.toggle("hidden", !entries.length);
}

function render() {
    if (!ready || !me.name || !currentCode) return;
    if (!game) { if (gameLoaded) return; showScreen("s-loading"); return; }
    const players = plist(game);
    const mine = game.players[me.id];
    if (!mine) { if (!leaving) exitGame("You were removed from the game."); return; }
    const s = S();
    $("btn-chat").classList.remove("hidden");
    syncChat(mine);

    /* toast for game events */
    if (game.event) {
        if (eventsSeeded && game.event.id !== lastEventId) toast(game.event.text);
        lastEventId = game.event.id;
    }
    eventsSeeded = true;

    /* rules text follows the host's settings */
    $("rule-hide").textContent = fmtLen(s.hide); $("rule-ping").textContent = fmtLen(s.ping);
    $("rule-spy").classList.toggle("hidden", !s.spy);

    if (game.status === "lobby") {
        destroyMap(); lastRound = null; endingSent = false; releaseAwake();
        document.body.removeAttribute("data-role");
        $("req-overlay").classList.add("hidden"); $("bounds-warn").classList.add("hidden");
        startTracking();
        showScreen("s-lobby");
        $("lobby-code").textContent = currentCode;
        $("lobby-count").textContent = `${players.length}/${CONFIG.MAX_PLAYERS}`;
        const isHost = game.host === me.id;
        const sig = "L" + JSON.stringify(players.map(p => [p.id, p.name, !!p.loc])) + game.host;
        if (sig !== lastSig) {
            lastSig = sig;
            $("lobby-list").innerHTML = players.map(p =>
                `<li><span class="who">${avatar(p.name)}${esc(p.name)}</span><span class="actions"><span class="tag">${[p.id === game.host ? "Host" : "", p.id === me.id ? "You" : "", p.loc ? "Location on" : "Location off"].filter(Boolean).join(" · ")}</span>${isHost && p.id !== me.id ? `<button class="mini danger" data-act="kick" data-id="${p.id}" type="button">Remove</button>` : ""}</span></li>`).join("");
        }
        SETTING_KEYS.forEach(k => {
            const el = $("set-" + k);
            if (document.activeElement !== el) el.value = String(s[k]);
            el.disabled = !isHost;
        });
        $("presets").classList.toggle("hidden", !isHost);
        $("settings-hint").textContent = isHost ? (s.radius > 0 ? "The play area is centered on your location when you start." : "") : "Only the host can change settings.";
        $("btn-start").classList.toggle("hidden", !isHost);
        $("btn-start").disabled = players.length < CONFIG.MIN_PLAYERS;
        $("lobby-hint").textContent = isHost
            ? (players.length < CONFIG.MIN_PLAYERS ? `Waiting for players. You need at least ${CONFIG.MIN_PLAYERS}.` : "Start whenever everyone has joined.")
            : "Waiting for the host to start.";
        return;
    }

    if (game.status === "ended") { renderEnd(players); return; }

    /* ---- playing ---- */
    showScreen("s-game");
    const isHunter = mine.role === "hunter";
    document.body.dataset.role = mine.role;
    if (lastRound !== game.round) {
        lastRound = game.round; lastPing = -1; pingSnapshot = []; pingHist = {}; lastPingPos = {};
        endingSent = false; lastSig = ""; reqSeen = null; boundsWarned = false; radarSig = ""; feedHtml = "";
        destroyMap(); ensureMap(); drawArea(); startTracking(); keepAwake(); pushLocation(); renderSoundBtn();
    }
    if (!ackedRounds.has(game.round)) {
        if (coverRound !== game.round) {   /* hide the role until the player taps, so nobody can peek */
            coverRound = game.round;
            $("role-cover").classList.remove("hidden"); $("role-reveal-inner").classList.add("hidden");
        }
        $("role-reveal").classList.remove("hidden");
        $("reveal-role").textContent = ROLE_NAMES[mine.role];
        $("reveal-role").className = "reveal-role " + mine.role;
        $("reveal-text").textContent = roleText(mine.role, s);
        $("overlay").classList.remove("hidden");
    }
    $("role-chip").textContent = ROLE_NAMES[mine.role];
    $("role-chip").className = "role-chip " + mine.role;
    $("btn-end").classList.toggle("hidden", game.host !== me.id);
    $("btn-caught").classList.toggle("hidden", isHunter || !!mine.caught);
    $("out-banner").classList.toggle("hidden", !mine.caught);
    checkBounds();

    /* a hunter asked this hider to confirm a catch */
    const req = mine.catchRequest && !mine.caught ? mine.catchRequest : null;
    $("req-overlay").classList.toggle("hidden", !req);
    if (req) {
        $("req-text").textContent = `${req.byName} says they caught you. Were you caught?`;
        if (reqSeen !== req.at) { reqSeen = req.at; buzz([200, 100, 200]); beep([660, 880]); }
    }

    const elapsed = (now() - game.startedAt) / 1000;

    /* end conditions */
    const runners = players.filter(p => p.role !== "hunter");
    if (!endingSent) {
        if (runners.length && runners.every(p => p.caught)) { endingSent = true; update(gref(), { status: "ended", endReason: "allCaught" }); }
        else if (s.duration > 0 && elapsed >= s.duration) { endingSent = true; update(gref(), { status: "ended", endReason: "time" }); }
    }
    $("time-left").textContent = s.duration > 0 ? `Game ends in ${fmt(s.duration - elapsed)}` : "";

    /* clock + pings */
    let showRadar = false;
    if (elapsed < s.hide) {
        $("clock-label").textContent = isHunter ? "Hiders are hiding" : "Time to hide";
        $("clock-time").textContent = fmt(s.hide - elapsed);
        $("hide-wait").textContent = isHunter ? "Stay put until the timer hits zero." : "Get out of sight. Hunters can't see you yet.";
        $("map-status").textContent = "";
        setPhase(elapsed / s.hide * 100, false);
    } else {
        const since = elapsed - s.hide;
        const idx = Math.floor(since / s.ping);
        if (idx > lastPing) {
            lastPing = idx;
            if (isHunter) {
                pingSnapshot = players.filter(p => p.role !== "hunter" && !p.caught && p.lat != null);
                recordPing(pingSnapshot); drawPings(); radarSig = "";
                toast(pingSnapshot.length ? "Ping! Hider locations updated." : "Ping! No locations yet.");
                flashPing(); buzz(250); beep([880, 1100]);
            } else if (!mine.caught) {
                toast("Hunters just got a ping of your location. Move!");
                flashPing(); buzz(250); beep([880, 1100]);
            }
        }
        $("clock-label").textContent = isHunter ? "Next ping in" : "Hunters' next ping in";
        $("clock-time").textContent = fmt(s.ping - (since % s.ping));
        $("hide-wait").textContent = "";
        setPhase((since % s.ping) / s.ping * 100, true);
        showRadar = isHunter;
        if (isHunter) {
            let txt = pingSnapshot.length ? `${pingSnapshot.length} location${pingSnapshot.length > 1 ? "s" : ""} pinged.` : "No locations in this ping.";
            if (pingSnapshot.length && lastPos) {
                const near = pingSnapshot.map(p => ({ p, d: dist(lastPos, p) })).sort((a, b) => a.d - b.d)[0];
                txt += ` Closest: ${near.p.name}, ${fmtDist(near.d)} ${compass(bearing(lastPos, near.p))}.`;
            }
            $("map-status").textContent = txt;
        } else $("map-status").textContent = "Hunters see your position at each ping.";
    }
    updateRadar(showRadar);
    renderFeed();

    /* player list (re-render only on change so buttons stay clickable) */
    const sig = "G" + game.round + s.spy + JSON.stringify(players.map(p => [p.id, p.role, p.caught, p.accused, p.catchRequest ? p.catchRequest.by : null]));
    if (sig !== lastSig) {
        lastSig = sig;
        $("team-title").textContent = isHunter ? "Players" : mine.role === "spy" ? "Everyone" : "Hiders";
        $("team-list").innerHTML = players.map(p => {
            const shown = shownRole(p, mine);
            if (mine.role === "hider" && shown !== "hider") return "";
            let act = "";
            if (isHunter && !p.caught) {
                const rq = p.catchRequest;
                if (shown === "hider") {
                    act = rq ? (rq.by === me.id ? `<span class="tag">Waiting…</span><button class="mini" data-act="cancel" data-id="${p.id}" type="button">Cancel</button>` : `<span class="tag">Pending</span>`)
                        : `<button class="mini" data-act="catch" data-id="${p.id}" type="button">Catch</button>`;
                } else if (shown === "hunter" && s.spy && p.id !== me.id && !mine.accused) act = `<button class="mini danger" data-act="accuse" data-id="${p.id}" type="button">Accuse spy</button>`;
            }
            return `<li class="${shown}${p.caught ? " caught" : ""}"><span class="who">${avatar(p.name)}${esc(p.name)}</span><span class="actions"><span class="tag">${ROLE_NAMES[shown]}${p.id === me.id ? " · You" : ""}</span>${act}</span></li>`;
        }).join("");
    }
}

function awardRows(players) {
    const rows = [];
    const counts = {};
    players.forEach(p => { if (p.caughtBy) counts[p.caughtBy] = (counts[p.caughtBy] || 0) + 1; });
    const top = Object.entries(counts).sort((a, b) => b[1] - a[1])[0];
    if (top && game.players[top[0]]) rows.push(["Top hunter", `${game.players[top[0]].name} · ${top[1]} catch${top[1] > 1 ? "es" : ""}`]);
    const runners = players.filter(p => p.role !== "hunter");
    const alive = runners.filter(p => !p.caught);
    if (alive.length) rows.push(["Never caught", alive.map(p => p.name).join(", ")]);
    const caught = runners.filter(p => p.caught && p.caughtAt && game.startedAt).sort((a, b) => a.caughtAt - b.caughtAt);
    const t = p => fmt((p.caughtAt - game.startedAt) / 1000);
    if (caught.length) {
        rows.push(["First caught", `${caught[0].name} · ${t(caught[0])}`]);
        if (!alive.length && caught.length > 1) rows.push(["Last one standing", `${caught[caught.length - 1].name} · ${t(caught[caught.length - 1])}`]);
    }
    return rows;
}

function renderEnd(players) {
    stopTracking(); releaseAwake(); showScreen("s-end"); lastSig = "";
    document.body.removeAttribute("data-role");
    $("req-overlay").classList.add("hidden"); $("bounds-warn").classList.add("hidden");
    const spy = players.find(p => p.role === "spy");
    const win = winnerOf(players);
    $("end-title").textContent = WIN_TITLES[win];
    $("end-title").className = "end-title win-" + win;
    $("end-sub").textContent = (game.endReason === "time" ? "Time's up. " : "") + (spy ? `The spy was ${spy.name}${spy.caught ? " and got caught." : " and was never caught."}` : "");
    $("end-awards").innerHTML = awardRows(players).map(([k, v]) => `<li><span>${esc(k)}</span><span class="tag">${esc(v)}</span></li>`).join("") || `<li><span class="tag">No highlights this time.</span></li>`;
    $("end-list").innerHTML = players.map(p => {
        let status = "";
        if (p.role !== "hunter") status = p.caught ? ` · caught at ${p.caughtAt && game.startedAt ? fmt((p.caughtAt - game.startedAt) / 1000) : "?"}` : " · survived";
        return `<li class="${p.role}${p.caught ? " caught" : ""}"><span class="who">${avatar(p.name)}${esc(p.name)}</span><span class="tag">${ROLE_NAMES[p.role] || ""}${status}</span></li>`;
    }).join("");
    $("btn-lobby").classList.toggle("hidden", game.host !== me.id);
    if (confettiRound !== game.round) {
        confettiRound = game.round;
        confetti({ hunters: ["#ff6b57", "#f2b134", "#e8eef2"], hiders: ["#4fd18b", "#f2b134", "#e8eef2"], spy: ["#b794ff", "#f2b134", "#e8eef2"] }[win]);
    }
}
function shareResult() {
    const players = plist(game);
    shareText("Manhunt", `Manhunt: ${WIN_TITLES[winnerOf(players)]}! ${players.length} players, game ${currentCode}. Play with us:`, `${location.origin}${location.pathname}`);
}

/* ---------- Wire up ---------- */
$("btn-play").onclick = () => { landing = false; route(); };
$("logo-link").onclick = e => { e.preventDefault(); if (!currentCode) { landing = true; route(); } };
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
$("btn-share").onclick = shareInvite;
$("btn-share-result").onclick = shareResult;
$("btn-req-yes").onclick = () => respondRequest(true);
$("btn-req-no").onclick = () => respondRequest(false);
$("btn-sound").onclick = () => { soundOn = !soundOn; localStorage.setItem("mh_sound", soundOn ? "on" : "off"); renderSoundBtn(); if (soundOn) beep([880]); };
$("btn-recenter").onclick = () => { if (map && lastPos) map.flyTo({ center: [lastPos.lng, lastPos.lat], zoom: 17 }); else enableLocation(); };
document.querySelectorAll(".btn-enable-loc").forEach(b => { b.onclick = enableLocation; });
SETTING_KEYS.forEach(k => { $("set-" + k).addEventListener("change", e => changeSetting(k, e.target.value)); });
$("presets").addEventListener("click", e => { const b = e.target.closest("button[data-preset]"); if (b) applyPreset(b.dataset.preset); });
$("btn-copy").onclick = () => { navigator.clipboard && navigator.clipboard.writeText(currentCode); $("btn-copy").textContent = "Copied"; setTimeout(() => $("btn-copy").textContent = "Copy code", 1200); };
$("btn-rules").onclick = () => { $("role-reveal").classList.add("hidden"); $("overlay").classList.remove("hidden"); };
$("role-cover").onclick = () => { $("role-cover").classList.add("hidden"); $("role-reveal-inner").classList.remove("hidden"); };
$("btn-overlay-ok").onclick = () => { if (game && game.round && !$("role-reveal").classList.contains("hidden")) ackedRounds.add(game.round); $("overlay").classList.add("hidden"); };
$("btn-chat").onclick = openChat;
$("btn-chat-close").onclick = closeChat;
$("btn-chat-send").onclick = sendChat;
$("chat-input").addEventListener("keydown", e => { if (e.key === "Enter") sendChat(); });
$("chat-chips").addEventListener("click", e => { const b = e.target.closest("button[data-chip]"); if (b) sendText(b.dataset.chip); });
$("chat-tabs").addEventListener("click", e => { const b = e.target.closest("button[data-ch]"); if (!b) return; chatTab = b.dataset.ch; markRead(chatTab); renderChat(); renderChatBadge(); });
$("team-list").addEventListener("click", e => {
    const b = e.target.closest("button[data-act]"); if (!b) return;
    const id = b.dataset.id;
    if (b.dataset.act === "catch") catchPlayer(id); else if (b.dataset.act === "cancel") cancelRequest(id); else accuse(id);
});
$("lobby-list").addEventListener("click", e => { const b = e.target.closest("button[data-act='kick']"); if (b) kick(b.dataset.id); });

/* install as an app */
let installEvt = null;
window.addEventListener("beforeinstallprompt", e => { e.preventDefault(); installEvt = e; $("btn-install").classList.remove("hidden"); });
$("btn-install").onclick = async () => { if (!installEvt) return; installEvt.prompt(); await installEvt.userChoice; installEvt = null; $("btn-install").classList.add("hidden"); };
if (/iphone|ipad/i.test(navigator.userAgent) && !navigator.standalone) $("ios-hint").classList.remove("hidden");

setInterval(() => { if (game && currentCode && game.status === "playing") render(); }, 500);
$("in-name").value = me.name;
renderSoundBtn();
init();