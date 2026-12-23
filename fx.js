/* Sound, vibration, toasts, notifications and screen effects. */
import { $ } from "./util.js";

export const reducedMotion = matchMedia("(prefers-reduced-motion: reduce)").matches;
let quiet = false;
export const setQuiet = v => { quiet = v; };
let audioCtx = null, soundOn = localStorage.getItem("mh_sound") !== "off";
export const soundEnabled = () => soundOn;
export function setSound(v) { soundOn = v; localStorage.setItem("mh_sound", v ? "on" : "off"); }
export function unlockAudio() { try { audioCtx = audioCtx || new (window.AudioContext || window.webkitAudioContext)(); audioCtx.resume(); } catch (e) { } }
document.addEventListener("pointerdown", unlockAudio, { once: true });
export function beep(freqs = [880], dur = 0.16) {
    if (!soundOn || quiet || !audioCtx) return;
    try {
        freqs.forEach((f, i) => {
            const o = audioCtx.createOscillator(), g = audioCtx.createGain(), t = audioCtx.currentTime + i * (dur + 0.05);
            o.frequency.value = f; g.gain.value = 0.15; o.connect(g); g.connect(audioCtx.destination); o.start(t); o.stop(t + dur);
        });
    } catch (e) { }
}
export const buzz = p => { try { navigator.vibrate && navigator.vibrate(p); } catch (e) { } };

let toastTimer;
export function toast(msg) {
    const t = $("toast"); t.textContent = msg; t.classList.remove("hidden");
    clearTimeout(toastTimer); toastTimer = setTimeout(() => t.classList.add("hidden"), 4000);
}
export function flashPing() { const f = $("ping-flash"); f.classList.remove("go"); void f.offsetWidth; f.classList.add("go"); }

export function confetti(colors) {
    if (reducedMotion) return;
    const cv = $("confetti"), ctx = cv.getContext && cv.getContext("2d");
    if (!ctx) return;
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

/* System notifications. They only show while the page is in the background but still alive.
   Real push (phone locked, browser closed) needs a server, which this site doesn't have. */
export function notify(title, body) {
    try {
        if (!("Notification" in window) || Notification.permission !== "granted" || !document.hidden) return;
        if (navigator.serviceWorker && navigator.serviceWorker.controller) {
            navigator.serviceWorker.ready.then(r => r.showNotification(title, { body, icon: "icon-192.png", vibrate: [200, 100, 200], tag: "manhunt" }));
        } else new Notification(title, { body, icon: "icon-192.png" });
    } catch (e) { }
}
export async function askNotify() {
    if (!("Notification" in window)) return "unsupported";
    try { return await Notification.requestPermission(); } catch (e) { return "denied"; }
}