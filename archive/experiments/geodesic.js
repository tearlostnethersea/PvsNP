'use strict';

// 固定宏观长度 1，检查整条随机轨迹到解析测地线的最大距离。
const { seededRandom } = require('./walk.js');
const assert = require('node:assert/strict');
const rho = 0.4;
const sourceY = 0.5;
const radius = (1 + sourceY ** 2) / (2 * sourceY);

function experiment(steps, trials) {
  const ds = 1 / steps;
  const h = ds / rho;
  const random = seededRandom(2026);
  const exact = Array.from({ length: steps + 1 }, (_, k) => {
    const angle = k * ds / radius;
    return [radius * Math.sin(angle), radius * (1 - Math.cos(angle))];
  });
  let sum = 0;
  for (let trial = 0; trial < trials; trial++) {
    let ix = 0, iy = 0, ux = 1, uy = 0, maxError2 = 0;
    for (let k = 1; k <= steps; k++) {
      const x = h * ix, y = h * iy - sourceY;
      // F = -2 (X - C) / (1 + |X - C|²)
      const factor = 2 * ds / (1 + x * x + y * y);
      const vx = ux - factor * x, vy = uy - factor * y;
      const norm = Math.sqrt(vx * vx + vy * vy);
      ux = vx / norm;
      uy = vy / norm;

      // 四个区间依次对应 +x, -x, +y, -y。
      const z = random();
      if (z < 0.25 + rho * ux / 2) ix++;
      else if (z < 0.5) ix--;
      else if (z < 0.75 + rho * uy / 2) iy++;
      else iy--;

      const dx = ix * h - exact[k][0], dy = iy * h - exact[k][1];
      maxError2 = Math.max(maxError2, dx * dx + dy * dy);
    }
    sum += maxError2;
  }
  return { steps, h, rmsMax: Math.sqrt(sum / trials) };
}

const results = [100, 400, 1600, 6400].map(n => experiment(n, 1024));
console.table(results);
for (let i = 1; i < results.length; i++) {
  const ratio = results[i].rmsMax / results[i - 1].rmsMax;
  // 固定种子的数值回归检查，收敛性由正文的误差界证明。
  assert.ok(ratio > 0.4 && ratio < 0.6);
}
