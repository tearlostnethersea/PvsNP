'use strict';

// 指令改变条件概率，每个 token 始终是一条水平或竖直边。
const Clusters = (() => {
  const moves = [
    { token: '→', dx: 1, dy: 0, weight: 3 },
    { token: '←', dx: -1, dy: 0, weight: 1 },
    { token: '↑', dx: 0, dy: 1, weight: 1 },
    { token: '↓', dx: 0, dy: -1, weight: 1 },
  ];
  function model(n, target = 'none') {
    if (!Number.isSafeInteger(n) || n < 1 || !['none','A','B'].includes(target)) {
      throw new RangeError('请输入正整数规模和有效的目标');
    }
    const distance = (x, y, group) =>
      Math.abs(x - 2 * n) + Math.abs(y - (group === 'A' ? 4 : -4) * n);
    const inside = (x, y) => distance(x, y, 'A') <= n ? 'A'
      : distance(x, y, 'B') <= n ? 'B' : null;

    function probabilities(x, y) {
      const d = distance(x, y, target);
      const weights = moves.map(({dx, dy, weight}) =>
        target !== 'none' && distance(x + dx, y + dy, target) < d ? 15 * weight : weight);
      const z = weights.reduce((sum, w) => sum + w, 0);
      return weights.map(w => w / z);
    }

    function simulate(random, record = true) {
      // 所有实验先统一输出 →，随后最多再走 40n 步。
      let x = 1, y = 0;
      const path = record ? [[0, 0], [1, 0]] : null;
      let tokens = '→', hitA = null, hitB = null, core = null;
      for (let i = 1; i <= 40 * n; i++) {
        const p = probabilities(x, y);
        const z = random();
        let index = 0, cumulative = p[0];
        while (index < 3 && z >= cumulative) cumulative += p[++index];
        const move = moves[index];
        x += move.dx;
        y += move.dy;
        if (record) {
          path.push([x, y]);
          tokens += move.token;
        }
        const group = inside(x, y);
        if (group === 'A' && hitA === null) hitA = i + 1;
        if (group === 'B' && hitB === null) hitB = i + 1;
        if (target !== 'none' && distance(x, y, target) === 0) {
          core = i + 1;
          break;
        }
      }
      return { path, tokens: record ? tokens : null, hitA, hitB, core };
    }
    return { distance, inside, probabilities, simulate };
  }
  return { model, moves };
})();
if (typeof module !== 'undefined') module.exports = Clusters;
