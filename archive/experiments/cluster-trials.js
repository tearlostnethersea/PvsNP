'use strict';
const {model} = require('./clusters.js');
const {seededRandom} = require('./walk.js');
const rows = [];
for (const n of [1, 2, 4, 8, 16]) {
  for (const target of ['none', 'A']) {
    const experiment = model(n, target);
    const random = seededRandom(2026);
    let enteredA = 0, enteredB = 0, reachedCore = 0;
    for (let i = 0; i < 10000; i++) {
      const result = experiment.simulate(random, false);
      enteredA += result.hitA !== null;
      enteredB += result.hitB !== null;
      reachedCore += result.core !== null;
    }
    rows.push({n, target, enteredA, enteredB, reachedTargetCore: target === 'none' ? null : reachedCore});
  }
}
console.table(rows);
