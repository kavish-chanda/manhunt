/* Game modes: roles, win conditions, scoring, badges and who sees whom. Pure logic, no DOM. */
import { shuffle, fmtLen, dist } from "./util.js";

export const MODES = {
    classic: { name: "Classic Manhunt", blurb: "Hunters track the hiders. A spy hides among the hunters.", base: true, defaults: { hide: 300, ping: 90, duration: 0 } },
    infection: { name: "Infection", blurb: "Caught hiders turn into hunters. The last survivor wins.", base: true, defaults: { hide: 240, ping: 75, duration: 1800 } },
    sardines: { name: "Sardines", blurb: "One player hides. Whoever finds them hides too. The last seeker loses.", base: true, defaults: { hide: 180, ping: 90, duration: 1800 } },
    assassin: { name: "Assassin", blurb: "Everyone has a secret target. Take them out and inherit their target.", base: false, defaults: { hide: 120, ping: 90, duration: 2700 } },
    bomb: { name: "Hot Potato", blurb: "One player holds a bomb with a hidden fuse. Pass it on. Last one standing wins.", base: false, defaults: { hide: 60, ping: 60, duration: 1800 } },
    ctf: { name: "Capture the Flag", blurb: "Two teams. Steal the other team's flag and carry it home.", base: false, defaults: { hide: 60, ping: 75, duration: 1800 } }
};
export const modeOf = s => (s && MODES[s.mode]) ? s.mode : "classic";
export const isTeamMode = m => m === "classic" || m === "infection" || m === "sardines" || m === "ctf";
const hunterMode = m => m === "classic" || m === "infection" || m === "sardines";

export function roleName(mode, role) {
    if (mode === "ctf") return { red: "Red team", blue: "Blue team" }[role] || role;
    if (mode === "sardines") return { hunter: "Seeker", hider: "Sardine" }[role] || role;
    if (mode === "assassin" || mode === "bomb") return "Player";
    return { hunter: "Hunter", hider: "Hider", spy: "Spy" }[role] || role;
}

/* everything a player record is reset to at game start / back to the lobby */
export function blankFields() {
    return {
        role: null, perk: null, target: null, bomb: false, caught: false, caughtAt: null, caughtBy: null, accused: false,
        catchRequest: null, lat: null, lng: null, ts: null, kills: 0, finds: 0, tags: 0, captures: 0, infected: false, cloaks: 0, decoys: 0,
        cloakUntil: null, decoy: null, traps: 0, trap: null, mission: null, nextMissionAt: null, baseUsed: 0,
        medicUsed: false, stunUntil: null, jailUntil: null, ghostUsed: false, scansLeft: 0, scanReadyAt: null
    };
}

/* shuffle, then (if fair) put the players who've had this role least recently first */
export function leastFirst(ids, hist, key, fair) {
    const a = shuffle([...ids]);
    return fair && hist ? a.sort((x, y) => ((hist[x] || {})[key] || 0) - ((hist[y] || {})[key] || 0)) : a;
}
export const rcKey = (mode, role) => (mode === "classic" || mode === "infection") ? (role === "hunter" ? "hunter" : role === "spy" ? "spy" : null) : (mode === "sardines" && role === "hider" ? "sardine" : null);

export function assignRoles(mode, ids, s, hist) {
    const n = ids.length, out = {}, fair = s.fair !== 0 && !!hist;
    const mk = (role, extra = {}) => ({ role, perk: null, target: null, bomb: false, ...extra });
    if (mode === "sardines") { const o = leastFirst(ids, hist, "sardine", fair); o.forEach((id, i) => { out[id] = mk(i === 0 ? "hider" : "hunter"); }); return out; }
    if (mode === "assassin") { const o = shuffle([...ids]); o.forEach((id, i) => { out[id] = mk("player", { target: o[(i + 1) % n] }); }); return out; }
    if (mode === "bomb") { shuffle([...ids]).forEach((id, i) => { out[id] = mk("player", { bomb: i === 0 }); }); return out; }
    if (mode === "ctf") { shuffle([...ids]).forEach((id, i) => { out[id] = mk(i % 2 ? "blue" : "red"); }); return out; }
    const useSpy = s.spy === 1;
    let hc = s.hunters > 0 ? s.hunters : Math.max(1, Math.floor(n / 4));
    hc = Math.max(1, Math.min(hc, n - (useSpy ? 1 : 0) - 1));
    const spyId = useSpy ? leastFirst(ids, hist, "spy", fair)[0] : null;
    const hunters = new Set(leastFirst(ids.filter(id => id !== spyId), hist, "hunter", fair).slice(0, hc));
    ids.forEach(id => { out[id] = mk(id === spyId ? "spy" : hunters.has(id) ? "hunter" : "hider"); });
    if (mode === "classic" && s.specials === 1) {
        const hiders = shuffle(ids.filter(id => out[id].role === "hider")), hs = shuffle(ids.filter(id => out[id].role === "hunter"));
        if (hiders.length >= 4) out[hiders[0]].perk = "medic";
        if (hiders.length >= 6) out[hiders[1]].perk = "trapper";
        if (hs.length >= 2) out[hs[0]].perk = "scout";
    }
    return out;
}
export function chooseBounty(mode, assign, ids) {
    const pool = (mode === "classic" || mode === "infection") ? ids.filter(id => assign[id].role === "hider") : (mode === "assassin" || mode === "ctf") ? ids : [];
    return pool.length ? pool[Math.floor(Math.random() * pool.length)] : null;
}

/* does this player count as a "hider" for powers like cloak and decoy? */
export function hasPowers(mode, p) {
    if (mode === "bomb") return false;
    if (mode === "assassin") return !p.caught;
    if (mode === "ctf") return true;
    return p.role !== "hunter" && !p.caught;
}
export function startFields(mode, a, s) {
    const f = { ...blankFields(), role: a.role, perk: a.perk || null, target: a.target || null, bomb: !!a.bomb };
    if (s.powers === 1 && hasPowers(mode, { role: a.role, caught: false })) { f.cloaks = 1; f.decoys = 1; }
    if (a.perk === "trapper") f.traps = 1;
    if (a.role === "hunter") f.scansLeft = a.perk === "scout" ? 3 : 1;
    return f;
}
export const scanCooldown = p => p.perk === "scout" ? 120 : 240;
export const fuzzRadius = sinceSec => Math.max(0, 150 * (1 - sinceSec / 900));
export const ghostAllowed = (mode, p) => !!p.caught && !p.ghostUsed && (mode === "classic" || mode === "assassin" || mode === "bomb");

export function isOver(mode, players, game) {
    if (mode === "classic") { const r = players.filter(p => p.role !== "hunter"); return r.length > 0 && r.every(p => p.caught); }
    if (mode === "infection") return players.length > 0 && players.every(p => p.role === "hunter");
    if (mode === "sardines") return players.filter(p => p.role === "hunter").length <= 1;
    if (mode === "ctf") { const sc = (game && game.score) || {}, T = ((game && game.settings) || {}).ctfTarget || 3; return (sc.red || 0) >= T || (sc.blue || 0) >= T; }
    return players.filter(p => !p.caught).length <= 1;
}

export function outcome(mode, players, game) {
    const done = game.endReason === "allCaught";
    const ids = f => new Set(players.filter(f).map(p => p.id));
    const res = (win, title, sub, winners) => ({ win, title, sub, winners, cls: { hunters: "win-hunters", hiders: "win-hiders", spy: "win-spy", red: "win-hunters", blue: "win-blue" }[win] || "win-amber" });
    const timeNote = game.endReason === "time" ? "Time's up. " : "";
    if (mode === "classic") {
        const spy = players.find(p => p.role === "spy");
        const hidersLeft = players.some(p => p.role === "hider" && !p.caught);
        const win = done ? "hunters" : (spy && !spy.caught) ? "spy" : hidersLeft ? "hiders" : "hunters";
        const title = { hunters: "Hunters win", hiders: "Hiders win", spy: "The spy wins" }[win];
        const sub = timeNote + (spy ? `The spy was ${spy.name}${spy.caught ? " and got caught." : " and was never caught."}` : "");
        return res(win, title, sub, ids(p => p.role === (win === "hunters" ? "hunter" : win === "hiders" ? "hider" : "spy")));
    }
    if (mode === "infection") {
        const left = players.filter(p => p.role !== "hunter");
        if (done || !left.length) return res("hunters", "Everyone's infected", "The infection spread to every player.", ids(p => p.role === "hunter" && !p.infected));
        return res("hiders", "Survivors win", timeNote + `${left.length} survivor${left.length > 1 ? "s" : ""} made it.`, ids(p => p.role !== "hunter"));
    }
    if (mode === "sardines") {
        const seekers = players.filter(p => p.role === "hunter");
        if (done && seekers.length === 1) return res("player", `${seekers[0].name} is the last seeker`, "Everyone else found the sardines first.", ids(p => p.id !== seekers[0].id));
        if (seekers.length > 1) return res("hiders", "The sardines win", timeNote + `${seekers.length} seekers never found them.`, ids(p => p.role === "hider"));
        return res("hiders", "The sardines win", "", ids(() => true));
    }
    if (mode === "ctf") {
        const sc = game.score || {}, r = sc.red || 0, b = sc.blue || 0;
        if (r === b) return res("player", "Draw", timeNote + `${r} - ${b}`, ids(() => true));
        const win = r > b ? "red" : "blue";
        return res(win, `${win === "red" ? "Red" : "Blue"} team wins`, timeNote + `${r} - ${b}`, ids(p => p.role === win));
    }
    const alive = players.filter(p => !p.caught);
    if (mode === "assassin") {
        let winners = alive;
        if (!done && alive.length > 1) { const top = Math.max(...alive.map(p => p.kills || 0)); winners = alive.filter(p => (p.kills || 0) === top); }
        return res("player", winners.length === 1 ? `${winners[0].name} wins` : "Shared victory", timeNote + (winners.length === 1 ? `${winners[0].kills || 0} takedown${winners[0].kills === 1 ? "" : "s"}.` : "Tied on takedowns."), new Set(winners.map(p => p.id)));
    }
    const survivors = alive.length ? alive : players;
    return res("player", survivors.length === 1 ? `${survivors[0].name} wins` : "Survivors win", timeNote + (survivors.length === 1 ? "The last one standing." : "Nobody blew up."), new Set(survivors.map(p => p.id)));
}

/* points for the series scoreboard */
export function scoresFor(mode, players, out, game, endedMs) {
    const t0 = game.startedAt || 0, end = endedMs || game.endedAt || Date.now(), res = {};
    const catches = {};
    players.forEach(p => { if (p.caughtBy) catches[p.caughtBy] = (catches[p.caughtBy] || 0) + 1; });
    const mins = ms => Math.max(0, Math.floor(ms / 60000));
    const bounty = game.bountyId ? players.find(x => x.id === game.bountyId) : null;
    players.forEach(p => {
        const survived = mins(((p.caught && p.caughtAt) ? p.caughtAt : end) - t0), win = out.winners.has(p.id);
        let pts = 0;
        if (mode === "classic" || mode === "infection") {
            pts += (catches[p.id] || 0) * 10 + (win ? 25 : 0);
            if (p.role !== "hunter" || p.infected) { pts += survived * 2; if (!p.caught && !p.infected) pts += 30; }
            if (p.role === "spy" && !p.caught) pts += 20;
        } else if (mode === "sardines") pts += (p.finds || 0) * 15 + (win ? 20 : 0);
        else if (mode === "ctf") pts += (p.tags || 0) * 10 + (p.captures || 0) * 30 + (win ? 40 : 0);
        else if (mode === "assassin") pts += (p.kills || 0) * 20 + (win ? 50 : 0) + survived * 2;
        else pts += survived * 3 + (win ? 50 : 0);
        if (bounty) { if (p.id === bounty.id && !p.caught) pts += 50; if (bounty.caughtBy === p.id) pts += 40; }
        res[p.id] = Math.round(pts);
    });
    return res;
}

/* pings: who gets them, who is shown, who is warned */
export function receivesPings(mode, v, bountyId) {
    if (v.caught) return false;
    const base = hunterMode(mode) ? v.role === "hunter" : true;
    return base || (!!bountyId && v.id !== bountyId);
}
export function pingTargets(mode, v, players, bountyId) {
    if (v.caught) return [];
    let list = [];
    if (mode === "classic" || mode === "infection") list = v.role === "hunter" ? players.filter(p => p.role !== "hunter" && !p.caught) : [];
    else if (mode === "sardines") list = v.role === "hunter" ? players.filter(p => p.role === "hider") : [];
    else if (mode === "assassin") { const t = players.find(p => p.id === v.target && !p.caught); list = t ? [t] : []; }
    else if (mode === "ctf") list = players.filter(p => p.role !== v.role);
    else if (!v.bomb) { const h = players.find(p => p.bomb && !p.caught); list = h ? [h] : []; }
    if (bountyId && v.id !== bountyId) { const b = players.find(p => p.id === bountyId && !p.caught); if (b && !list.some(p => p.id === b.id)) list = [...list, b]; }
    return list;
}
export function isWarned(mode, v, players, bountyId) {
    if (v.caught) return false;
    if (bountyId && v.id === bountyId) return true;
    if (mode === "classic" || mode === "infection") return v.role !== "hunter";
    if (mode === "sardines") return v.role === "hider";
    if (mode === "ctf") return true;
    if (mode === "assassin") return players.some(p => !p.caught && p.target === v.id);
    return !!v.bomb;
}
export const sharesLocation = (mode, p) => !p.caught;

/* how a player appears to the viewer */
export function shownRole(mode, p, viewer) {
    if (mode === "classic" || mode === "infection") {
        if (p.caught && p.role === "spy") return "spy";
        if (viewer.role === "spy") return p.role;
        if (p.role === "spy") return viewer.role === "hunter" ? "hunter" : "hider";
    }
    return p.role;
}
export function visibleTo(mode, p, viewer) {
    if (hunterMode(mode) && viewer.role === "hider") return shownRole(mode, p, viewer) === "hider";
    return true;
}
export function channelsFor(mode, mine, status) {
    if (status === "playing" && mine) {
        if (mode === "ctf" && (mine.role === "red" || mine.role === "blue")) return ["all", mine.role];
        if (hunterMode(mode)) {
            if (mine.role === "hunter") return ["all", "hunters"];
            if (mine.role === "hider") return ["all", "hiders"];
            if (mine.role === "spy") return ["all", "hunters", "hiders"];
        }
    }
    return ["all"];
}

/* what button (if any) the viewer gets next to a player */
export function rowKind(mode, v, t, s, nowMs) {
    if (t.id === v.id) return null;
    if (mode === "classic" || mode === "infection") {
        if (v.role === "hunter" && !t.caught) {
            if (t.role === "hider") return "catch";
            if ((t.role === "hunter" || t.role === "spy") && s.spy === 1 && !v.accused) return "accuse";
        }
        if (mode === "classic" && v.perk === "medic" && v.role === "hider" && !v.medicUsed && t.caught && t.role === "hider") return "revive";
        return null;
    }
    if (mode === "sardines") return v.role === "hunter" && t.role === "hider" ? "catch" : null;
    if (mode === "ctf") return v.role !== t.role && !(nowMs && ((v.jailUntil || 0) > nowMs || (t.jailUntil || 0) > nowMs)) ? "catch" : null;
    if (mode === "assassin") return !v.caught && !t.caught && v.target === t.id ? "catch" : null;
    return v.bomb && !v.caught && !t.caught ? "pass" : null;
}

export function chipText(mode, mine) {
    if (mode === "bomb") return mine.caught ? "Out" : mine.bomb ? "You have the bomb" : "Player";
    if (mode === "assassin") return mine.caught ? "Out" : "Assassin";
    const base = roleName(mode, mine.role);
    const perk = { medic: "Medic", trapper: "Trapper", scout: "Scout" }[mine.perk];
    return perk ? `${base} · ${perk}` : base;
}

export function roleText(mode, mine, s) {
    const perk = { medic: " Special: you can revive one caught hider.", trapper: " Special: you can set one trap that stuns the first hunter who walks into it.", scout: " Special: you get extra scans." }[mine.perk] || "";
    const extra = (s.bounty ? " A bounty is on one player: their position is shown to everyone at every ping." : "");
    if (mode === "classic") {
        if (mine.role === "hunter") return "Wait while the hiders hide. When the timer ends you get a ping of their locations. Tag a hider, tap Catch, and they confirm." + (s.spy ? " One of your fellow 'hunters' is the spy, and you get one accusation." : "") + perk + extra;
        if (mine.role === "hider") return "Get out of sight before the timer ends. Hunters see your location at every ping, and you get a warning each time." + perk + extra;
        return "You're a hider who looks like a hunter. Blend in with the hunters and avoid being accused. If you're never caught, you win." + extra;
    }
    if (mode === "infection") {
        if (mine.role === "hunter") return "Find the survivors. Everyone you catch becomes a hunter too, so the pack keeps growing." + extra;
        return "Hide and survive. If a hunter catches you, you join them. The last survivor wins." + extra;
    }
    if (mode === "sardines") {
        if (mine.role === "hider") return "You're the sardine. Hide before the timer ends. When a seeker finds you and you confirm, they hide with you.";
        return "Find the sardines using the pings. When you find them, tap Found them and join them. The last seeker to find the group loses.";
    }
    if (mode === "ctf") return `You're on the ${mine.role} team. Walk to the ${mine.role === "red" ? "blue" : "red"} flag, grab it, and carry it back to your own base. Tag enemies to send them to jail.` + extra;
    if (mode === "assassin") return "You have one secret target. Every ping shows you where they are, and shows them they're being watched. Catch them, they confirm, and you inherit their target. Last one alive wins." + extra;
    return mine.bomb ? "You have the bomb! Get close to someone and pass it before it blows up." : "Someone has a bomb with a hidden fuse. Stay away from them, or take it and pass it on. Last one standing wins.";
}

export function rulesFor(mode, s) {
    const hide = fmtLen(s.hide), ping = fmtLen(s.ping), head = "Up to 20 players join one game with a code.";
    const m = {
        classic: [head + " Roles are random: hunters, hiders and a spy.", `Hiders get ${hide} to hide. Hunters wait.`, `Then hunters get a ping of the hiders' locations every ${ping}. Hiders get a warning each time.`,
            "When a hunter tags a hider, they tap Catch and the hider confirms.", ...(s.spy ? ["The spy is a hider who pretends to be a hunter. Each hunter gets one accusation, and a right guess puts the spy out right away."] : []), "Hunters win when every hider is caught."],
        infection: [head + " Hunters start the infection.", `Survivors get ${hide} to hide.`, `Then hunters get a ping every ${ping}.`, "Whoever a hunter catches becomes a hunter too.", "Hunters win when everyone is infected. Survivors win if time runs out."],
        sardines: [head + " One player is the sardine.", `The sardine gets ${hide} to hide.`, `Then seekers get a ping of every sardine every ${ping}.`, "When a seeker finds the group, they confirm and join the sardines.", "The last seeker to find the group loses."],
        assassin: [head + " Everyone gets one secret target.", `After ${hide} to spread out, you get a ping of your target every ${ping}. They get a warning too.`, "Catch your target, they confirm, and you take over their target.", "If someone hunting you gets close, you'll get a danger alert.", "Last one alive wins. If time runs out, most takedowns wins."],
        bomb: [head + " One player starts with a bomb.", `After ${hide} to spread out, everyone sees the bomb holder every ${ping}.`, "The fuse is hidden and random. Pass the bomb to someone you tag and they confirm.", "Whoever holds it when it blows is out.", "Last one standing wins."],
        ctf: [head + " Players split into a red and a blue team.", `After ${hide} to spread out, flags can be taken. Everyone gets a ping of the other team every ${ping}.`, "Walk to the enemy flag to pick it up. Carry it to your own base while your flag is home to score.", "Tag an enemy and they confirm: they go to jail for 45 seconds, and a flag carrier drops the flag back at its base.", `First team to ${s.ctfTarget || 3} captures wins, or whoever leads when time runs out.`]
    }[mode];
    const extras = [];
    if (s.bounty && mode !== "sardines" && mode !== "bomb") extras.push("One player carries a bounty. Their position is shown to everyone at every ping. Catching them earns bonus points.");
    if (s.twists) extras.push("Random twists will shake the game up every few minutes.");
    if (s.drops && mode !== "bomb") extras.push("Supply drops appear on the map. The first player to reach one gets a power-up.");
    if (s.alert && mode !== "bomb") extras.push("Your phone pulses when a danger gets close. No direction, just a warning.");
    return [...m, ...extras, "Use the Chat button to talk to everyone" + (isTeamMode(mode) ? " or just your team." : "."), "Stay safe: stay off roads and private property, don't play alone in the dark, and use SOS if you need help."];
}

/* random twists the host can fire */
export function twistPool(mode, level, s) {
    const pool = ["bonusPing", "freeze"];
    if (mode !== "bomb" && s.powers) pool.push("bonusCloak");
    if (s.radius > 0) pool.push("shrink");
    if (level === 2) { pool.push("reveal"); if (mode === "assassin") pool.push("swap"); }
    return pool;
}
export function dropReward(mode, p) {
    if (p.role === "hunter" && (mode === "classic" || mode === "infection" || mode === "sardines")) return "scan";
    if (mode === "classic" && p.role !== "hunter") return ["cloak", "decoy", "trap"][Math.floor(Math.random() * 3)];
    return ["cloak", "decoy"][Math.floor(Math.random() * 2)];
}
export function tallyVotes(votes) {
    const counts = {};
    Object.values(votes || {}).forEach(m => { if (MODES[m]) counts[m] = (counts[m] || 0) + 1; });
    const top = Math.max(0, ...Object.values(counts));
    const best = Object.keys(counts).filter(m => counts[m] === top);
    return { counts, winner: top ? best[Math.floor(Math.random() * best.length)] : null };
}

/* walking distance from a trail of [t, lat, lng] points, ignoring GPS jitter and jumps */
export function trailDistance(pts) {
    let d = 0;
    for (let i = 1; i < pts.length; i++) { const s = dist({ lat: pts[i - 1][1], lng: pts[i - 1][2] }, { lat: pts[i][1], lng: pts[i][2] }); if (s >= 4 && s < 400) d += s; }
    return Math.round(d);
}

export const BADGES = {
    ghost: { name: "Ghost", desc: "Survive 20 minutes without getting caught." },
    sharpshooter: { name: "Sharpshooter", desc: "Catch 3 or more players in one game." },
    ironlegs: { name: "Iron Legs", desc: "Walk 3 km in one game." },
    spymaster: { name: "Spy Master", desc: "Win a game as the spy." },
    lastone: { name: "Last One Standing", desc: "Win Assassin or Hot Potato." },
    flagrunner: { name: "Flag Runner", desc: "Capture a flag in Capture the Flag." },
    bountyhunter: { name: "Bounty Hunter", desc: "Catch the player with the bounty." },
    veteran: { name: "Veteran", desc: "Play 10 games." },
    champion: { name: "Champion", desc: "Win 5 games." }
};
export function evalBadges(c) {
    const { mode, mine, players, out, secs, meters, stats, game } = c, got = [];
    const catches = players.filter(p => p.caughtBy === mine.id).length;
    if ((mode === "classic" || mode === "infection" || mode === "sardines") && mine.role !== "hunter" && !mine.caught && secs >= 1200) got.push("ghost");
    if (catches >= 3) got.push("sharpshooter");
    if (meters >= 3000) got.push("ironlegs");
    if (mine.role === "spy" && !mine.caught && out.winners.has(mine.id)) got.push("spymaster");
    if ((mode === "assassin" || mode === "bomb") && out.winners.size === 1 && out.winners.has(mine.id)) got.push("lastone");
    if (mode === "ctf" && (mine.captures || 0) >= 1) got.push("flagrunner");
    if (game.bountyId && players.some(p => p.id === game.bountyId && p.caughtBy === mine.id)) got.push("bountyhunter");
    if (stats.games >= 10) got.push("veteran");
    if (stats.wins >= 5) got.push("champion");
    return got;
}