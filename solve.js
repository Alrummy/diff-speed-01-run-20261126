const SENTINEL = -1000000000;
const KEEP = 0, DELETE = 1, INSERT = 2;

function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  let count = 0;
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines[count++] = parts[i] + '\n';
  if (parts[last] !== '') lines[count++] = parts[last];
  lines.length = count;
  return lines;
}

function addRun(kinds, counts, kind, count) {
  if (count <= 0) return;
  const last = kinds.length - 1;
  if (last >= 0 && kinds[last] === kind) counts[last] += count;
  else { kinds.push(kind); counts.push(count); }
}

function middleRuns(aIds, bIds, N, M) {
  if (N === 0 && M === 0) return [[], []];
  let history = new Int32Array(1 << 20);
  history.fill(SENTINEL);
  let needed = 1;
  const ensure = (size) => {
    if (size <= history.length) return;
    let cap = history.length;
    while (cap < size) cap *= 2;
    const next = new Int32Array(cap);
    next.fill(SENTINEL);
    next.set(history);
    history = next;
  };
  let x = 0;
  while (x < N && x < M && aIds[x] === bIds[x]) x++;
  history[0] = x;
  if (x === N && x === M) return [[], []];
  let finalD = -1, finalK = 0;
  const maxD = N + M;
  for (let d = 1; d <= maxD; d++) {
    const rowStart = (d * (d + 1)) / 2;
    const prevStart = ((d - 1) * d) / 2;
    ensure(rowStart + d + 1);
    for (let j = 0, k = -d; j <= d; j++, k += 2) {
      const delX0 = j > 0 ? history[prevStart + j - 1] : SENTINEL;
      const insX = j < d ? history[prevStart + j] : SENTINEL;
      const canDel = delX0 !== SENTINEL && delX0 < N;
      const canIns = insX !== SENTINEL && (insX - (k + 1)) < M;
      if (!canDel && !canIns) { history[rowStart + j] = SENTINEL; continue; }
      const delX = canDel ? delX0 + 1 : SENTINEL;
      x = (canDel && (!canIns || delX >= insX)) ? delX : insX;
      let y = x - k;
      while (x < N && y < M && aIds[x] === bIds[y]) { x++; y++; }
      history[rowStart + j] = x;
      if (x === N && y === M) { finalD = d; finalK = k; break; }
    }
    if (finalD !== -1) break;
  }
  if (finalD < 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  const revKinds = [], revCounts = [];
  x = N;
  let y = M;
  let k = finalK;
  for (let d = finalD; d >= 1; d--) {
    const j = (k + d) >> 1;
    const prevStart = ((d - 1) * d) / 2;
    const delX0 = j > 0 ? history[prevStart + j - 1] : SENTINEL;
    const insX = j < d ? history[prevStart + j] : SENTINEL;
    const canDel = delX0 !== SENTINEL && delX0 < N;
    const canIns = insX !== SENTINEL && (insX - (k + 1)) < M;
    const delX = canDel ? delX0 + 1 : SENTINEL;
    const deletion = canDel && (!canIns || delX >= insX);
    const startX = deletion ? delX : insX;
    const startY = startX - k;
    addRun(revKinds, revCounts, KEEP, x - startX);
    if (deletion) {
      addRun(revKinds, revCounts, DELETE, 1);
      x = startX - 1;
      y = x - (k - 1);
      k--;
    } else {
      addRun(revKinds, revCounts, INSERT, 1);
      x = startX;
      y = x - (k + 1);
      k++;
    }
  }
  addRun(revKinds, revCounts, KEEP, x);
  const kinds = [], counts = [];
  for (let i = revKinds.length - 1; i >= 0; i--) addRun(kinds, counts, revKinds[i], revCounts[i]);
  return [kinds, counts];
}

function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old), b = tokenize(input.new);
  const n = a.length, m = b.length;
  const ids = new Map();
  const aIds = new Int32Array(n), bIds = new Int32Array(m);
  let nextId = 0;
  for (let i = 0; i < n; i++) {
    let id = ids.get(a[i]);
    if (id === undefined) { id = nextId++; ids.set(a[i], id); }
    aIds[i] = id;
  }
  for (let i = 0; i < m; i++) {
    let id = ids.get(b[i]);
    if (id === undefined) { id = nextId++; ids.set(b[i], id); }
    bIds[i] = id;
  }
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  if (prefix === n && prefix === m) return `makefun-diff/1 old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  const N = n - prefix - suffix, M = m - prefix - suffix;
  const [midKinds, midCounts] = middleRuns(aIds.subarray(prefix, prefix + N), bIds.subarray(prefix, prefix + M), N, M);
  const kinds = [], counts = [];
  addRun(kinds, counts, KEEP, prefix);
  for (let i = 0; i < midKinds.length; i++) addRun(kinds, counts, midKinds[i], midCounts[i]);
  addRun(kinds, counts, KEEP, suffix);

  const changes = [];
  let o = 0, p = 0, deleted = 0, inserted = 0;
  for (let r = 0; r < kinds.length; r++) {
    const kind = kinds[r], count = counts[r];
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (!c || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i], h = hunks[hunks.length - 1];
    if (h && c.o - (h[h.length - 1].o + h[h.length - 1].dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi], first = h[0], last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      while (at < c.o) out.push(written('=', a[at++]));
      for (let j = 0; j < c.dels; j++) out.push(written('-', a[c.o + j]));
      for (let j = 0; j < c.ins; j++) out.push(written('+', b[c.p + j]));
      at = c.o + c.dels;
    }
    while (at < oldEnd) out.push(written('=', a[at++]));
  }
  return out.join('');
}
