'use strict';
const test = require('node:test');
const assert = require('node:assert/strict');
const { create, probabilities } = require('./walk.js');

test('原点没有初始输出，第一步从落点取值', () => {
  const draws = [0, 0.8, 0.6];
  const walk = create({ random: () => draws.shift() });
  assert.equal(walk.current.bits, null);
  assert.equal(walk.current.step, 0);
  assert.deepEqual(walk.next(), { step: 1, x: 1, y: 0, direction: '+x', bits: '10', p: [0.9, 0.5] });
  assert.equal(draws.length, 0);
});

test('四个等长区间对应四个单位步，边界归到下一区间', () => {
  const points = [[1, 0], [-1, 0], [0, 1], [0, -1]];
  for (const [i, point] of points.entries()) {
    for (const u of [i / 4, (i + 1) / 4 - Number.EPSILON]) {
      const {x, y} = create({ random: () => u }).next();
      assert.deepEqual([x, y], point);
    }
  }
});

test('沿正负轴对称，同射线偏向相同，原点无偏', () => {
  assert.deepEqual(probabilities(0, 0, 1), [0.5, 0.5]);
  assert.deepEqual(probabilities(0, -3, 1), [0.5, 0]);
  assert.deepEqual(probabilities(0, 4, 1), [0.5, 1]);
  assert.deepEqual(probabilities(-3, 0, 1), [0, 0.5]);
  assert.deepEqual(probabilities(5, 0, 1), [1, 0.5]);
  assert.deepEqual(probabilities(3, 4), probabilities(6, 8));
  assert.deepEqual(probabilities(123, -456, 0), [0.5, 0.5]);
  assert.ok(probabilities(2, 1)[0] > probabilities(1, 2)[0]);
  assert.throws(() => create({bias: -0.1}), RangeError);
  assert.throws(() => create({bias: 1.1}), RangeError);
  assert.throws(() => create({seed: -1}), RangeError);
});

test('重访同一格点和返回原点均重新抽取两位', () => {
  const draws = [0, 0, 0, 0.25, 0.2, 0.8, 0, 0.95, 0.9];
  const walk = create({random: () => draws.shift()});
  const first = walk.next();
  const origin = walk.next();
  const again = walk.next();
  assert.deepEqual([origin.x, origin.y, origin.bits], [0, 0, '10']);
  assert.deepEqual([first.x, first.y, first.bits], [1, 0, '11']);
  assert.deepEqual([again.x, again.y, again.bits], [1, 0, '00']);
  assert.equal(draws.length, 0);
});

test('固定种子可重放，偏向只改变输出，四向频率接近 1/4', () => {
  const a = create({seed: 42}), b = create({seed: 42}), c = create({seed: 42, bias: 0});
  const counts = {'+x':0, '-x':0, '+y':0, '-y':0};
  let different = 0;
  for (let i = 0; i < 20000; ++i) {
    const last = a.current;
    const entry = a.next();
    assert.deepEqual(entry, b.next());
    const control = c.next();
    assert.equal(entry.direction, control.direction);
    assert.equal(Math.abs(entry.x-last.x) + Math.abs(entry.y-last.y), 1);
    assert.match(entry.bits, /^[01]{2}$/);
    different += entry.bits !== control.bits;
    counts[entry.direction]++;
  }
  assert.ok(different > 0);
  for (const n of Object.values(counts)) assert.ok(Math.abs(n / 20000 - 0.25) < 0.015);
});
