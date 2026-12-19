/* Small helpers shared by the app. Nothing here touches the game state. */
export const $ = id => document.getElementById(id);
export const esc = s => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
export const fmt = s => { s = Math.max(0, Math.ceil(s)); return String(Math.floor(s / 60)).padStart(2, "0") + ":" + String(s % 60).padStart(2, "0"); };
export const fmtLen = s => s % 60 === 0 ? (s / 60) + (s === 60 ? " minute" : " minutes") : s + " seconds";
export const fmtDist = m => m < 1000 ? Math.round(m) + " m" : (m / 1000).toFixed(1) + " km";
export const uid = () => Math.random().toString(36).slice(2, 10);
export const rand = (a, b) => a + Math.random() * (b - a);
export function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1));[a[i], a[j]] = [a[j], a[i]]; } return a; }
export const initial = name => Array.from(name || "?")[0].toUpperCase();
export const color = name => { let h = 0; for (const c of String(name)) h = (h * 31 + c.charCodeAt(0)) % 360; return `hsl(${h} 65% 58%)`; };
export const avatarHtml = (name, emoji) => emoji
    ? `<span class="avatar emoji">${esc(emoji)}</span>`
    : `<span class="avatar" style="background:${color(name)}">${esc(initial(name))}</span>`;
export const markerFace = (name, emoji) => emoji || initial(name);

export function dist(a, b) {
    const R = 6371000, rad = x => x * Math.PI / 180, dLa = rad(b.lat - a.lat), dLo = rad(b.lng - a.lng);
    const h = Math.sin(dLa / 2) ** 2 + Math.cos(rad(a.lat)) * Math.cos(rad(b.lat)) * Math.sin(dLo / 2) ** 2;
    return 2 * R * Math.asin(Math.sqrt(h));
}
export function bearing(a, b) {
    const rad = x => x * Math.PI / 180;
    const y = Math.sin(rad(b.lng - a.lng)) * Math.cos(rad(b.lat));
    const x = Math.cos(rad(a.lat)) * Math.sin(rad(b.lat)) - Math.sin(rad(a.lat)) * Math.cos(rad(b.lat)) * Math.cos(rad(b.lng - a.lng));
    return (Math.atan2(y, x) * 180 / Math.PI + 360) % 360;
}
export const compass = d => ["N", "NE", "E", "SE", "S", "SW", "W", "NW"][Math.round(d / 45) % 8];
/* point `meters` away from (lat,lng) in direction `brg` degrees */
export function destination(lat, lng, brg, meters) {
    const d = meters / 6371000, b = brg * Math.PI / 180, la = lat * Math.PI / 180, lo = lng * Math.PI / 180;
    const la2 = Math.asin(Math.sin(la) * Math.cos(d) + Math.cos(la) * Math.sin(d) * Math.cos(b));
    const lo2 = lo + Math.atan2(Math.sin(b) * Math.sin(d) * Math.cos(la), Math.cos(d) - Math.sin(la) * Math.sin(la2));
    return { lat: la2 * 180 / Math.PI, lng: lo2 * 180 / Math.PI };
}
export function circle(lat, lng, r) {
    const pts = [];
    for (let i = 0; i <= 64; i++) { const p = destination(lat, lng, i / 64 * 360, r); pts.push([p.lng, p.lat]); }
    return { type: "Feature", properties: {}, geometry: { type: "Polygon", coordinates: [pts] } };
}
/* sunset time for a place and day (NOAA approximation, good to a few minutes) */
export function sunsetOf(lat, lng, date = new Date()) {
    const rad = Math.PI / 180;
    const doy = Math.floor((date - new Date(date.getFullYear(), 0, 0)) / 86400000);
    const g = 2 * Math.PI / 365 * (doy - 1);
    const eqt = 229.18 * (0.000075 + 0.001868 * Math.cos(g) - 0.032077 * Math.sin(g) - 0.014615 * Math.cos(2 * g) - 0.040849 * Math.sin(2 * g));
    const decl = 0.006918 - 0.399912 * Math.cos(g) + 0.070257 * Math.sin(g) - 0.006758 * Math.cos(2 * g) + 0.000907 * Math.sin(2 * g) - 0.002697 * Math.cos(3 * g) + 0.00148 * Math.sin(3 * g);
    const cosHa = Math.cos(90.833 * rad) / (Math.cos(lat * rad) * Math.cos(decl)) - Math.tan(lat * rad) * Math.tan(decl);
    if (cosHa > 1 || cosHa < -1) return null;
    const ha = Math.acos(cosHa) / rad;
    const minutes = 720 - 4 * (lng - ha) - eqt;
    return new Date(Date.UTC(date.getFullYear(), date.getMonth(), date.getDate()) + minutes * 60000);
}
export const clock = d => d.toLocaleTimeString([], { hour: "numeric", minute: "2-digit" });
export const qrUrl = text => "https://api.qrserver.com/v1/create-qr-code/?size=260x260&margin=8&data=" + encodeURIComponent(text);