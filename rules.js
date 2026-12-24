// ================= THE RACE: track, driving, computer drivers, letters, special moves =================
// Plain numbers only: no drawing, sound or network, so whole races can be tested in a blink.
// Metres and seconds. yaw 0 faces +z and grows to the LEFT; lat is metres to the RIGHT of the centre line.
// Handling numbers started from Turbo Kart Rally (MIT, BridgeMind) and were retuned for these rides.
const Rules = (() => {
  const STEP = 1 / 60, LAPS = 2, HALF = 7.5, SOFT = 2.8, WALL = HALF + SOFT, DS = 2, TAU = Math.PI * 2;
  const IDS = ['mamma', 'jack', 'memmo', 'gab'];
  const TUNE = { speed: 26, steer: 1.75, drift: 1, cpu: .94 };          // the four sliders in the settings panel
  const clamp = (x, a = 0, b = 1) => Math.min(b, Math.max(a, x)), wrap = (a) => Math.atan2(Math.sin(a), Math.cos(a));

  // ---------------------------------------------------------------- the track: a closed curve round the lake
  const KNOTS = [[0, -20], [0, 60], [6, 128], [52, 168], [104, 150], [140, 178], [200, 186], [244, 146], [232, 92],
    [262, 44], [254, -22], [206, -48], [190, -96], [140, -124], [92, -98], [52, -118], [10, -86]].map((p) => p.map((q) => q * 1.32));
  const track = (() => {
    const n = KNOTS.length, dense = [];
    for (let i = 0; i < n; i++) { const [a, b, c, d] = [-1, 0, 1, 2].map((k) => KNOTS[(i + k + n) % n]); for (let j = 0; j < 60; j++) { const t = j / 60, t2 = t * t, t3 = t2 * t; dense.push([0, 1].map((q) => .5 * (2 * b[q] + (c[q] - a[q]) * t + (2 * a[q] - 5 * b[q] + 4 * c[q] - d[q]) * t2 + (3 * b[q] - a[q] - 3 * c[q] + d[q]) * t3))); } }
    const at = [0]; for (let i = 0; i < dense.length; i++) { const a = dense[i], b = dense[(i + 1) % dense.length]; at.push(at[i] + Math.hypot(b[0] - a[0], b[1] - a[1])); }
    const N = Math.round(at[dense.length] / DS), L = at[dense.length], ds = L / N, X = new Float64Array(N), Z = new Float64Array(N), Y = new Float64Array(N), K = new Float64Array(N);
    for (let i = 0, j = 0; i < N; i++) { const s = i * ds; while (at[j + 1] < s) j++; const u = (s - at[j]) / (at[j + 1] - at[j]), a = dense[j], b = dense[(j + 1) % dense.length]; X[i] = a[0] + (b[0] - a[0]) * u; Z[i] = a[1] + (b[1] - a[1]) * u; }
    for (let i = 0; i < N; i++) { const a = (i + N - 1) % N, b = (i + 1) % N; Y[i] = Math.atan2(X[b] - X[a], Z[b] - Z[a]); }
    for (let i = 0; i < N; i++) K[i] = wrap(Y[(i + 2) % N] - Y[(i + N - 2) % N]) / (4 * ds);
    return { N, L, ds, X, Z, Y, K };
  })();
  const { N, L, ds } = track, modL = (s) => ((s % L) + L) % L;
  // a point s metres along the track and lat metres to the right of its centre
  function place(s, lat = 0) { const q = modL(s) / ds, i = Math.floor(q) % N, j = (i + 1) % N, u = q - Math.floor(q), yaw = track.Y[i] + wrap(track.Y[j] - track.Y[i]) * u; return { x: track.X[i] + (track.X[j] - track.X[i]) * u - Math.cos(yaw) * lat, z: track.Z[i] + (track.Z[j] - track.Z[i]) * u + Math.sin(yaw) * lat, yaw }; }
  const bend = (s) => track.K[Math.round(modL(s) / ds) % N];               // + bends left, 1 / radius
  // where a kart is on the track, searching only near where it was
  function locate(k, wide = 7) {
    let best = 1e9, bi = k.i; for (let q = -wide; q <= wide; q++) { const i = (k.i + q + N) % N, d = (track.X[i] - k.x) ** 2 + (track.Z[i] - k.z) ** 2; if (d < best) { best = d; bi = i; } }
    const y = track.Y[bi], dx = k.x - track.X[bi], dz = k.z - track.Z[bi], along = dx * Math.sin(y) + dz * Math.cos(y), s = modL(bi * ds + along);
    let step = s - k.s; if (step > L / 2) step -= L; if (step < -L / 2) step += L; k.i = bi; k.s = s; k.prog += step; k.lat = -dx * Math.cos(y) + dz * Math.sin(y); k.road = place(s).yaw;
  }

  // ---------------------------------------------------------------- things on the road
  const PADS = [[.115, 2.5], [.30, -3], [.52, 0], [.735, 3], [.90, -2]].map(([f, lat]) => ({ s: f * L, lat }));   // candy arrows that push you
  const RAMPS = [[.215, 0], [.625, 0]].map(([f, lat]) => ({ s: f * L, lat, half: 4.2 }));
  const WORD = 'OCONOMOWOC';
  // the letters keep running down the road, so where they are depends only on the race clock
  const letterPlace = (i, t) => ({ s: 40 + i * (L - 60) / 10 + 3.6 * Math.max(0, t), lat: 4.6 * Math.sin(t * .55 + i * 2.1) });

  // snowballs roll from one side of the road to the other, always at the same four places. Like the letters, only
  // the race clock says where, so every computer agrees. One that bursts rolls back in from the next snowbank
  const BALLS = [.165, .39, .57, .78].map((f, i) => ({ s: f * L, phase: i * 1.7 + .4 })), ROLL = .62, BALL_R = 1.2;
  const ballPlace = (i, t) => ({ s: BALLS[i].s, lat: 6.2 * Math.sin(Math.max(0, t) * ROLL + BALLS[i].phase) });
  const ballBack = (i, t) => { const turn = (t + 2.5) * ROLL + BALLS[i].phase - Math.PI / 2; return (Math.ceil(turn / Math.PI) * Math.PI + Math.PI / 2 - BALLS[i].phase) / ROLL; };
  function snowed(k) { k.v *= .5; k.boost = 0; k.snow = 1.5; }             // half the speed, and about 1.5 s to get it back

  // ---------------------------------------------------------------- a racer
  const GRID = [[-9, -3.4], [-9, 3.4], [-17, -3.4], [-17, 3.4]];
  function kart(id, slot) { const [s, lat] = GRID[slot], p = place(s, lat); const k = { id, x: p.x, z: p.z, yaw: p.yaw, v: 0, slip: 0, y: 0, vy: 0, i: Math.round(modL(s) / ds) % N, s: modL(s), prog: s, lat, road: p.yaw, steer: 0, drift: 0, charge: 0, level: 0, hop: 0, boost: 0, power: 1, spin: 0, slow: 0, snow: 0, safe: 0, meter: .35, lap: 0, done: 0, wrong: 0, pads: 0, held: false, fired: false, pace: 1, letters: 0, remote: false, cpu: false, stuck: 0 }; locate(k); return k; }
  function race(order) { return { t: -3.6, karts: order.map(kart), patches: [], taken: WORD.split('').map(() => ({ by: null, until: 0 })), balls: BALLS.map(() => ({ until: 0 })), events: [], serial: 1 }; }
  const push = (k, seconds, power = 1) => { k.power = k.boost > 0 ? Math.max(k.power, power) : power; k.boost = Math.max(k.boost, seconds); };
  function spin(R, k, why) { if (k.spin > 0 || k.safe > 0 || k.done) return false; k.spin = .95; k.drift = 0; k.charge = 0; k.level = 0; k.boost = 0; k.safe = 2.6; R.events.push({ e: 'spin', id: k.id, why }); return true; }
  function rescue(k) { const p = place(k.s); Object.assign(k, { x: p.x, z: p.z, yaw: p.yaw, v: 9, slip: 0, y: 2.4, vy: 0, drift: 0, charge: 0, level: 0, spin: 0, safe: 1.6, wrong: 0, stuck: 0 }); locate(k); }

  const LEVELS = [.55, 1.25, 2.1], TURBO = [.55, .95, 1.45];               // seconds of drifting -> seconds of boost
  function drive(R, k, inp, dt) {
    const go = R.t >= 0; for (const q of ['boost', 'spin', 'slow', 'snow', 'safe', 'pads']) k[q] = Math.max(0, k[q] - dt);
    if (go && !k.done) k.meter = Math.min(1, k.meter + dt / 13);
    const free = go && k.spin <= 0, ground = k.y <= 0, soft = Math.abs(k.lat) > HALF && ground && k.boost <= 0, want = free ? clamp(inp.steer || 0, -1, 1) : 0, held = free && !!inp.drift; k.steer += (want - k.steer) * (1 - Math.exp(-13 * dt));

    // forward speed
    let top = TUNE.speed * k.pace; if (k.done) top *= .62; if (k.slow > 0) top *= .74; if (soft) top *= .62; if (k.boost > 0) top += 8.5 * k.power;
    if (!go) k.v = 0; else if (k.spin > 0) k.v = Math.max(3, k.v - 17 * dt); else if (k.boost > 0 && k.v < top) k.v = Math.min(top, k.v + 42 * dt); else if (inp.brake && !k.done) k.v = Math.max(0, k.v - 30 * dt); else if (k.v < top) k.v = Math.min(top, k.v + 13 * Math.max(.3, 1.6 - 1.25 * k.v / top) * dt); else k.v = Math.max(top, k.v - (soft ? 30 : 9) * dt);

    // drifting: hold through a bend, let go for a push
    if (held && !k.drift && ground && k.v > 11 && Math.abs(want) > .22) { k.drift = Math.sign(want); k.charge = 0; k.level = 0; k.vy = 2.3; k.y = .01; R.events.push({ e: 'drift', id: k.id }); }
    if (k.drift && (!held || k.v < 8)) { if (!held && k.level && k.spin <= 0) { push(k, TURBO[k.level - 1], .7 + .15 * k.level); R.events.push({ e: 'turbo', id: k.id, level: k.level }); } k.drift = 0; k.charge = 0; k.level = 0; }
    if (k.drift && !soft) { const into = want * k.drift; k.charge += dt * TUNE.drift * (1 + .35 * into); const l = LEVELS.filter((q) => k.charge >= q).length; if (l > k.level) { k.level = l; R.events.push({ e: 'spark', id: k.id, level: l }); } }

    // steering: yaw rate, then grip pulls the slide back in line
    const hold = clamp(k.v / 8) * (1 - .14 * clamp(k.v / TUNE.speed)) * TUNE.steer, rate = (k.drift ? k.drift * (.66 + .56 * k.steer * k.drift) * hold * 1.12 : k.steer * hold) * (ground ? 1 : .55), yaw0 = k.yaw;
    k.yaw -= rate * dt; if (free && !k.drift) k.yaw += wrap(k.road - k.yaw) * .85 * (1 - Math.abs(want)) * dt;       // a gentle hand back to the road
    const turn = k.yaw - yaw0, f = k.v * Math.cos(turn) - k.slip * Math.sin(turn), r = k.slip * Math.cos(turn) + k.v * Math.sin(turn), speed = Math.hypot(k.v, k.slip);
    k.slip = r * Math.exp(-(!ground ? .4 : k.drift ? 3 : k.spin > 0 ? 2.5 : 11) * dt); k.v = k.v > 1 ? Math.max(f, Math.min(k.v, Math.sqrt(Math.max(0, speed * speed * .998 - k.slip * k.slip)))) : k.v;
    const sx = Math.sin(k.yaw), cz = Math.cos(k.yaw); k.x += (sx * k.v - cz * k.slip) * dt; k.z += (cz * k.v + sx * k.slip) * dt;
    if (k.y > 0 || k.vy > 0) { k.vy -= 23 * dt; k.y += k.vy * dt; if (k.y <= 0) { if (k.vy < -5) { R.events.push({ e: 'land', id: k.id, hard: -k.vy }); push(k, .35, .8); } k.y = 0; k.vy = 0; } }
    const before = k.prog; locate(k);

    // snowbanks: slide along, never stop dead
    if (Math.abs(k.lat) > WALL) { const side = Math.sign(k.lat), p = place(k.s, side * WALL); k.x = p.x; k.z = p.z; const rel = wrap(k.yaw - k.road), hit = Math.max(0, -side * Math.sin(rel) * k.v + side * k.slip * Math.cos(rel)); if (hit > 5 && !k.done) R.events.push({ e: 'wall', id: k.id, hard: hit }); k.yaw += (side * .03 - rel) * (hit > 1 ? .16 : .05); k.v *= hit > 5 ? .86 : .994; k.slip *= .2; if (hit > 9) k.drift = 0; k.lat = side * WALL; }

    // pads, ramps
    if (go && ground) for (const p of PADS) if (k.pads <= 0 && Math.abs(k.lat - p.lat) < 2.6 && Math.abs(wrap((k.s - p.s) / L * TAU)) * L / TAU < 2.6) { k.pads = 1; push(k, .85, 1); R.events.push({ e: 'pad', id: k.id }); }
    if (go && ground && k.v > 9) for (const p of RAMPS) if (Math.abs(k.lat - p.lat) < p.half && before % L < p.s && k.prog % L >= p.s) { k.vy = 6.2 + .13 * k.v; k.y = .3; k.drift = 0; R.events.push({ e: 'jump', id: k.id }); }

    // facing the wrong way, or going nowhere: put back on the road
    if (go && !k.done) { k.wrong = Math.cos(k.yaw - k.road) < -.2 ? k.wrong + dt : 0; k.stuck = k.v < 2 && !inp.brake ? k.stuck + dt : 0; if (k.wrong > 1.3 || k.stuck > 2.5) rescue(k); }
    const lap = Math.floor(k.prog / L); if (go && lap > k.lap && !k.done) { k.lap = lap; if (lap >= LAPS) { k.done = R.t; k.drift = 0; R.events.push({ e: 'finish', id: k.id, t: R.t }); } else R.events.push({ e: 'lap', id: k.id, lap }); }
    if (free && !k.done && inp.special && !k.fired && k.meter >= 1) special(R, k); k.fired = !!inp.special;
  }

  // ---------------------------------------------------------------- special moves
  function special(R, k) {
    k.meter = 0; const ev = { e: 'special', id: k.id };
    if (k.id === 'mamma') { let best = null; for (const o of R.karts) { const gap = o.prog - k.prog; if (o !== k && !o.done && gap > 1 && gap < 60 && (!best || gap < best.prog - k.prog)) best = o; } push(k, best ? 1.2 : 1.0, 1); if (best) { ev.on = best.id; if (!best.remote) best.slow = 1.0; } }
    if (k.id === 'jack') { const p = place(k.s - 3.4, k.lat); ev.patch = { n: k.id + R.serial++, x: p.x, z: p.z, by: 'jack', until: R.t + 16 }; R.patches.push(ev.patch); push(k, 1.32, 1); }
    if (k.id === 'memmo') { k.vy = 12.5; k.y = Math.max(k.y, .05); k.drift = 0; push(k, 1.70, 1.05); k.safe = Math.max(k.safe, 1.2); }
    if (k.id === 'gab') push(k, 1.40, 1.05);
    R.events.push(ev);
  }
  // a special move or a letter that happened on another computer
  function hear(R, ev) { const k = R.karts.find((q) => q.id === ev.id), on = R.karts.find((q) => q.id === ev.on); if (ev.e === 'special') { if (on && !on.remote) on.slow = 1.0; if (ev.patch) R.patches.push({ ...ev.patch }); } if (ev.e === 'letter') { R.taken[ev.i] = { by: ev.id, until: R.t + 7 }; if (k) k.letters = ev.n; } if (ev.e === 'ball' && R.balls[ev.i]) { R.balls[ev.i].until = +ev.until || 0; if (k) k.snow = 1.5; } if (ev.e === 'gone') R.patches = R.patches.filter((p) => p.n !== ev.n); if (ev.e === 'finish' && k) k.done = ev.t; }

  // ---------------------------------------------------------------- a computer driver. Same controls, same rules
  function think(R, k, dt, humans) {
    const m = k.mind || (k.mind = { lane: 0, aim: (Math.random() * 2 - 1) * 3, next: 0, want: 0, nerve: .7 + Math.random() * .5, wait: 1 + Math.random() * 3 }), out = { steer: 0, drift: false, special: false, brake: false };
    m.next -= dt; if (m.next < 0) { m.next = 1.5 + Math.random() * 2.5; m.aim = (Math.random() * 2 - 1) * 4; m.sway = (Math.random() - .5) * .05; }
    // stay near the people: ease off when far ahead, press on when far behind
    const lead = humans.length ? Math.max(...humans.map((h) => h.prog)) : k.prog; k.pace = TUNE.cpu + clamp((lead - k.prog) / 110, -1, 1) * (lead > k.prog ? .06 : .09);
    const look = 7 + k.v * .5, near = bend(k.s + 9), far = bend(k.s + 24), curve = Math.abs(far) > Math.abs(near) ? far : near; let lane = m.aim * (1 - clamp(Math.abs(curve) * 22, 0, .8)) - clamp(curve * 130, -4.6, 4.6);
    for (const p of R.patches) { const d = Math.hypot(p.x - k.x, p.z - k.z); if (d < 26 && p.by !== k.id) { const q = Math.sin(k.yaw) * (p.x - k.x) + Math.cos(k.yaw) * (p.z - k.z), side = -Math.cos(k.yaw) * (p.x - k.x) + Math.sin(k.yaw) * (p.z - k.z); if (q > 0 && Math.abs(side) < 2.6 && m.nerve < 1.02) lane = k.lat - Math.sign(side || 1) * 3.4; } }
    for (let i = 0; i < BALLS.length; i++) { const d = modL(BALLS[i].s - k.s); if (d < 3 || d > 45 || m.nerve > 1.08) continue; const p = ballPlace(i, R.t + d / Math.max(8, k.v)); if (R.t + 1 > R.balls[i].until && Math.abs(p.lat - lane) < 3.4) lane = p.lat + (p.lat > 0 ? -3.6 : 3.6); }
    if (Math.abs(curve) < .012) { let best = 24; for (let i = 0; i < 10; i++) if (R.t > R.taken[i].until) { const p = letterPlace(i, R.t); let d = modL(p.s - k.s); if (d > 6 && d < best && m.nerve > .85) { best = d; lane = p.lat; } } }
    for (const o of R.karts) if (o !== k) { const g = o.prog - k.prog; if (g > 0 && g < 9 && Math.abs(o.lat - k.lat) < 2.6 && o.v < k.v + 1) lane = clamp(o.lat + (k.lat >= o.lat ? 3.6 : -3.6), -6, 6); }
    m.lane += (clamp(lane, -6, 6) - m.lane) * (1 - Math.exp(-3 * dt)); const p = place(k.s + look, m.lane), aim = Math.atan2(p.x - k.x, p.z - k.z), err = wrap(aim - k.yaw) + (m.sway || 0);
    if (k.drift) { const travel = k.yaw - Math.atan2(k.slip, Math.max(4, k.v)), e = wrap(aim - travel), rate = -e * 3 - near * k.v * .9; out.steer = clamp((rate * k.drift / (TUNE.steer * .96) - .66) / .56, -1, 1) * k.drift; out.drift = !(Math.abs(near) < .012 || k.level >= (m.nerve > .95 ? 3 : 2) || Math.sign(near) === k.drift || Math.abs(k.lat) > HALF - .6); if (!out.drift) m.rest = .8; }
    else { out.steer = clamp(-err * 2.7, -1, 1); m.rest = (m.rest || 0) - dt; if (m.rest < 0 && Math.abs(near) > .022 && Math.abs(far) > .018 && Math.sign(near) === Math.sign(far) && Math.sign(out.steer) === -Math.sign(near) && Math.abs(k.lat) < HALF - 1 && k.v > 15) out.drift = true; }
    if (k.meter >= 1) { m.wait -= dt; const calm = Math.abs(near) < .02 && Math.abs(far) < .025, near_ = (a, b) => R.karts.some((o) => o !== k && !o.done && o.prog - k.prog > a && o.prog - k.prog < b); if (m.wait < 0 && ((k.id === 'mamma' && near_(3, 55)) || (k.id === 'jack' && near_(-40, -4)) || (k.id === 'memmo' && calm) || (k.id === 'gab' && calm) || m.wait < -5)) { out.special = true; m.wait = 1 + Math.random() * 3; } }
    return out;
  }

  // ---------------------------------------------------------------- one step of the whole race. inputs: id -> what that player is doing
  function step(R, inputs, humanIds = []) {
    const dt = STEP; R.t += dt; const humans = R.karts.filter((k) => humanIds.includes(k.id) && !k.done);
    for (const k of R.karts) { if (k.remote) continue; const auto = k.cpu || k.done; if (!auto) k.pace = 1; drive(R, k, auto ? think(R, k, dt, humans) : inputs[k.id] || {}, dt); }
    // bumps: only the racers this computer drives are moved
    for (let i = 0; i < R.karts.length; i++) for (let j = i + 1; j < R.karts.length; j++) { const a = R.karts[i], b = R.karts[j], dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz) || .01; if (d > 2.7 || Math.abs(a.y - b.y) > 1.7 || (a.remote && b.remote)) continue;
      const nx = dx / d, nz = dz / d, over = 2.7 - d, share = a.remote || b.remote ? .5 : .5, close = ((Math.sin(a.yaw) * a.v - Math.sin(b.yaw) * b.v) * nx + (Math.cos(a.yaw) * a.v - Math.cos(b.yaw) * b.v) * nz); for (const [k, s] of [[a, -1], [b, 1]]) if (!k.remote) { k.x += s * nx * over * share; k.z += s * nz * over * share; if (close > 0) { const side = -Math.cos(k.yaw) * nx + Math.sin(k.yaw) * nz, ahead = Math.sin(k.yaw) * nx + Math.cos(k.yaw) * nz; k.slip = clamp(k.slip + s * side * (close * .7 + 1.6), -8, 8); k.v = Math.max(0, k.v + s * ahead * close * .5); } }
      if (close > 1.5 && R.t > (R.quiet || 0)) { R.quiet = R.t + .35; R.events.push({ e: 'bump', id: a.id, on: b.id, hard: close }); } }
    // letters and slippery patches
    if (R.t > 0) for (const k of R.karts) { if (k.remote || k.done) continue; for (let i = 0; i < 10; i++) if (R.t > R.taken[i].until) { const p = letterPlace(i, R.t), g = modL(p.s - k.s + L / 2) - L / 2; if (Math.abs(g) < 2.3 && Math.abs(p.lat - k.lat) < 2.2 && k.y < 2.2) { k.letters++; R.taken[i] = { by: k.id, until: R.t + 7 }; push(k, .5, .8); k.meter = Math.min(1, k.meter + .15); R.events.push({ e: 'letter', id: k.id, i, n: k.letters }); } }
      for (let i = 0; i < BALLS.length; i++) if (R.t > R.balls[i].until && k.safe <= 0 && k.spin <= 0 && k.y < 1.9) { const q = ballPlace(i, R.t), p = place(q.s, q.lat); if (Math.hypot(p.x - k.x, p.z - k.z) < BALL_R + 1.05) { snowed(k); R.balls[i].until = ballBack(i, R.t); R.events.push({ e: 'ball', id: k.id, i, until: R.balls[i].until }); } }
      for (const p of R.patches) if (p.by !== k.id && k.y < .5 && Math.hypot(p.x - k.x, p.z - k.z) < 2.1 && spin(R, k, 'mint')) { p.until = 0; R.events.push({ e: 'gone', id: k.id, n: p.n }); } }
    R.patches = R.patches.filter((p) => p.until > R.t);
  }
  // finished racers first, by time; then whoever has gone furthest
  const ranking = (R) => [...R.karts].sort((a, b) => (a.done && b.done ? a.done - b.done : a.done ? -1 : b.done ? 1 : b.prog - a.prog));
  return { STEP, LAPS, HALF, SOFT, WALL, IDS, TUNE, WORD, PADS, RAMPS, GRID, BALLS, BALL_R, track, place, bend, letterPlace, ballPlace, race, step, ranking, hear, locate, wrap, clamp, think };
})();
if (typeof window !== 'undefined') window.Rules = Rules;
