import { readFileSync, writeFileSync, readdirSync } from 'node:fs';

// Per-byte dispatch for one body character (after the two country letters
// and the two check digits):
//   digit  -> multiply the running value by 10,  add 0..9
//   letter -> multiply the running value by 100, add 10..35
//   other  -> multiplier 0 (space, LF, or a byte that spoils the line)
const MUL = new Uint8Array(256);
const ADD = new Uint8Array(256);
// Upper-case form of an ASCII letter, or 0 for any other byte.
const UP = new Uint8Array(256);
for (let b = 48; b <= 57; b++) { MUL[b] = 10; ADD[b] = b - 48; }
for (let b = 65; b <= 90; b++) { MUL[b] = 100; ADD[b] = b - 55; UP[b] = b; }
for (let b = 97; b <= 122; b++) { MUL[b] = 100; ADD[b] = b - 87; UP[b] = b - 32; }

// Two-byte dispatch: PAIR[(b1 << 8) | b2] packs one step for both bytes as
// (multiplier << 14) | (addend << 2) | count, where count is how many of
// the two bytes are body characters (a space contributes multiplier 1,
// addend 0, count 0). Pairs holding LF or a spoiling byte are 0 and fall
// back to single-byte handling; pairs holding LF are negative (below).
// Only the 63 relevant byte values
// (space, digits, letters) need entries.
const PAIR = new Int32Array(65536);
{
  const rel = [32];
  for (let b = 48; b <= 57; b++) rel.push(b);
  for (let b = 65; b <= 90; b++) rel.push(b);
  for (let b = 97; b <= 122; b++) rel.push(b);
  for (const b1 of rel) {
    const m1 = MUL[b1], a1 = ADD[b1], base = b1 << 8;
    for (const b2 of rel) {
      const m2 = MUL[b2], a2 = ADD[b2];
      let code;
      if (m1 !== 0 && m2 !== 0) code = ((m1 * m2) << 14) | ((a1 * m2 + a2) << 2) | 2;
      else if (m1 !== 0) code = (m1 << 14) | (a1 << 2) | 1;
      else if (m2 !== 0) code = (m2 << 14) | (a2 << 2) | 1;
      else code = 1 << 14;
      PAIR[base | b2] = code;
    }
    // A pair ending in LF carries the negated single-byte step, so the
    // body loop can finish the line without a fallback iteration.
    PAIR[base | 10] = m1 !== 0 ? -((m1 << 14) | (a1 << 2) | 1) : -(1 << 14);
  }
  // A pair starting with LF is the negated identity step.
  for (let b2 = 0; b2 < 256; b2++) PAIR[(10 << 8) | b2] = -(1 << 14);
}

// One ulp below 1/97. For an exact integer r <= 8e15, floor(r * RECIP) is
// either floor(r / 97) or one less, never more, so subtracting
// floor(r * RECIP) * 97 and then 97 once if still >= 97 gives r mod 97
// without a division.
const RECIP = 0.010309278350515462;

function solve(inp, out) {
  // Plain Uint8Array views index faster than Buffers in the hot loop.
  inp = new Uint8Array(inp.buffer, inp.byteOffset, inp.length);
  out = new Uint8Array(out.buffer, out.byteOffset, out.length);
  const P = PAIR, U = UP, N = inp.length;
  let cap = out.length;
  let i = 0;
  let op = 0;
  while (i < N) {
    if (op + 11 > cap) {
      const bigger = new Uint8Array(cap * 2 + 64);
      bigger.set(out.subarray(0, op));
      out = bigger;
      cap = out.length;
    }
    let c1 = 88, c2 = 88, valid = 0, d1 = 0, d2 = 0;
    line: {
      // Fast path: compact "CCdd" at the line start (lower case allowed).
      const u1 = U[inp[i]], u2 = U[inp[i + 1]];
      if (u1 && u2 && inp[i + 2] >= 48 && inp[i + 2] <= 57 &&
          inp[i + 3] >= 48 && inp[i + 3] <= 57) {
        c1 = u1; c2 = u2;
        d1 = inp[i + 2] - 48; d2 = inp[i + 3] - 48;
        i += 4;
      } else {
        // Slow peel: skip spaces before each of the first four characters.
        let b = inp[i++];
        while (b === 32) b = inp[i++];
        let u = U[b];
        if (!u) {
          if (b !== 10) { const j = inp.indexOf(10, i); i = j < 0 ? N : j + 1; }
          break line;
        }
        c1 = u;
        b = inp[i++];
        while (b === 32) b = inp[i++];
        u = U[b];
        if (!u) {
          c1 = 88;
          if (b !== 10) { const j = inp.indexOf(10, i); i = j < 0 ? N : j + 1; }
          break line;
        }
        c2 = u;
        b = inp[i++];
        while (b === 32) b = inp[i++];
        if (!(b >= 48 && b <= 57)) {
          if (b !== 10) { const j = inp.indexOf(10, i); i = j < 0 ? N : j + 1; }
          break line;
        }
        d1 = b - 48;
        b = inp[i++];
        while (b === 32) b = inp[i++];
        if (!(b >= 48 && b <= 57)) {
          if (b !== 10) { const j = inp.indexOf(10, i); i = j < 0 ? N : j + 1; }
          break line;
        }
        d2 = b - 48;
      }
      // Body: fold characters into the running value r, two bytes at a
      // time. The rearranged number is body * 10^6 + prefix, and
      // 10^6 mod 97 = 27, so only the body needs the running reduction.
      // r is reduced whenever it passes 8e7; one unrolled step multiplies
      // by at most 100^4 = 1e8, so r stays <= 8e15, an exact integer.
      let r = 0, cnt = 0, bad = 0;
      for (;;) {
        let code1 = P[(inp[i] << 8) | inp[i + 1]];
        if (code1 > 0) {
          let code2 = P[(inp[i + 2] << 8) | inp[i + 3]];
          if (code2 > 0) {
            r = (r * (code1 >> 14) + ((code1 >> 2) & 4095)) * (code2 >> 14) +
                ((code2 >> 2) & 4095);
            cnt += (code1 & 3) + (code2 & 3);
            i += 4;
            if (r > 8e7) {
              r -= Math.floor(r * RECIP) * 97;
              if (r >= 97) r -= 97;
            }
            continue;
          }
          if (code2 < 0) {
            if (inp[i + 2] === 10) {
              // code1 ended the body; code2 starts with the LF itself.
              r = r * (code1 >> 14) + ((code1 >> 2) & 4095);
              cnt += code1 & 3;
              i += 3;
              break;
            }
            code2 = -code2;
            r = (r * (code1 >> 14) + ((code1 >> 2) & 4095)) * (code2 >> 14) +
                ((code2 >> 2) & 4095);
            cnt += (code1 & 3) + (code2 & 3);
            i += 4;
            break;
          }
        } else if (code1 < 0) {
          code1 = -code1;
          r = r * (code1 >> 14) + ((code1 >> 2) & 4095);
          cnt += code1 & 3;
          i += inp[i] === 10 ? 1 : 2;
          break;
        }
        // code1 or code2 is 0: a spoiling byte sits in the next four
        // bytes before any LF (a pair holding LF is negative, never 0),
        // so the line is invalid; skip the rest of it natively.
        const j = inp.indexOf(10, i);
        i = j < 0 ? N : j + 1;
        bad = 1;
        break;
      }
      if (bad === 0 && cnt >= 11 && cnt <= 30) {
        r -= Math.floor(r * RECIP) * 97;
        if (r >= 97) r -= 97;
        // prefix mod 97, with 10000 mod 97 = 9 and 100 mod 97 = 3:
        // ((c1-55)*10000 + (c2-55)*100 + check) mod 97.
        const t = r * 27 + 9 * (c1 - 55) + 3 * (c2 - 55) + d1 * 10 + d2;
        if (t - Math.floor(t * RECIP) * 97 === 1) valid = 1;
      }
    }
    out[op] = c1; out[op + 1] = c2; out[op + 2] = 32;
    if (valid) {
      out[op + 3] = 86; out[op + 4] = 65; out[op + 5] = 76;
      out[op + 6] = 73; out[op + 7] = 68; out[op + 8] = 10;
      op += 9;
    } else {
      out[op + 3] = 73; out[op + 4] = 78; out[op + 5] = 86;
      out[op + 6] = 65; out[op + 7] = 76; out[op + 8] = 73;
      out[op + 9] = 68; out[op + 10] = 10;
      op += 11;
    }
  }
  return out.subarray(0, op);
}

const name = readdirSync('/input')[0];
const inp = readFileSync('/input/' + name);
const out = solve(inp, Buffer.allocUnsafe(inp.length + 64));
writeFileSync('/output/' + name.replace(/\.in$/, '.out'), out);
