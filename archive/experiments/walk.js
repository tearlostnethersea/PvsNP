'use strict';

// 可直接由浏览器加载，也可在 Node 中独立运行实验。
const LatticeWalk = (() => {
  const directions = [
    { dx: 1, dy: 0, name: '+x' },
    { dx: -1, dy: 0, name: '-x' },
    { dx: 0, dy: 1, name: '+y' },
    { dx: 0, dy: -1, name: '-y' },
  ];
  const defaultBias = 0.8;

  function probabilities(x, y, bias = defaultBias) {
    if (!Number.isFinite(bias) || bias < 0 || bias > 1) {
      throw new RangeError('偏向强度必须在 0 到 1 之间');
    }
    const r = Math.hypot(x, y);
    if (r === 0) return [0.5, 0.5];
    return [(1 + bias * (x / r)) / 2, (1 + bias * (y / r)) / 2];
  }

  // Mulberry32 为每次实验提供可复现的 [0,1) 伪随机数。
  function seededRandom(seed) {
    if (!Number.isInteger(seed) || seed < 0 || seed > 0xffffffff) {
      throw new RangeError('种子必须是 0 到 4294967295 之间的整数');
    }
    let state = seed;
    return () => {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = Math.imul(state ^ (state >>> 15), state | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function create({ seed = 0, bias = defaultBias, random = seededRandom(seed) } = {}) {
    let current = { step: 0, x: 0, y: 0, direction: null, bits: null, p: probabilities(0, 0, bias) };
    function next() {
      // 每一步固定使用三次抽样，调节偏向不会改变同一种子的路径。
      const { dx, dy, name } = directions[Math.floor(random() * directions.length)];
      const x = current.x + dx;
      const y = current.y + dy;
      const p = probabilities(x, y, bias);
      const bits = p.map(q => random() < q ? '1' : '0').join('');
      current = { step: current.step + 1, x, y, direction: name, bits, p };
      return current;
    }
    return { get current() { return current; }, next };
  }

  return { create, probabilities, defaultBias, seededRandom };
})();

if (typeof module !== 'undefined') module.exports = LatticeWalk;
