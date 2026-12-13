'use strict';
const {model, moves} = require('./clusters.js');
const {seededRandom} = require('./walk.js');
const assert = require('node:assert/strict');
const test = require('node:test');
const close = (a,b) => assert.ok(Math.abs(a-b) < 1e-11, a + ' != ' + b);

test('无指令的指数鞅和两个群系的边界', () => {
  const n = 10, env = model(n);
  const p = env.probabilities(1,0);
  close(moves.reduce((v, {dx, dy}, i) => v+p[i]*2**(dy-dx),0),1);
  for(let x=n; x<=3*n; x++) for(let y=3*n; y<=5*n; y++) {
    if (env.inside(x,y) === 'A') {
      assert.ok(y-x>=n);
      assert.equal(env.inside(x,-y),'B');
    }
  }
});

test('所有相对方位均满足朝核心的概率下界与收缩界，A/B 镜像', () => {
  const a = model(3,'A'), b = model(3,'B');
  for(let x=4;x<=8;x++) for(let y=10;y<=14;y++) {
    const p=a.probabilities(x,y), q=b.probabilities(x,-y);
    close(p.reduce((sum,t)=>sum+t),1);
    [0,1,3,2].forEach((j,i)=>close(p[i],q[j]));
    const d=a.distance(x,y,'A');
    if(!d) continue;
    const toward=moves.reduce((s,{dx,dy},i)=>s+(a.distance(x+dx,y+dy,'A')<d?p[i]:0),0);
    assert.ok(toward >= .75-1e-12);
    assert.ok(.5*toward + 2*(1-toward) <= .875+1e-12);
  }
  assert.ok(64*(7/8)**40 < .5);
});

test('每个 token 只走一个相邻格点，第一步向右，记录首次命中', () => {
  for(const target of ['none','A','B']) {
    const m = model(4,target);
    for(let seed=0;seed<50;seed++) {
      const {path,tokens,hitA,hitB,core} = m.simulate(seededRandom(seed));
      assert.equal(tokens[0],'→');
      assert.equal(tokens.length,path.length-1);
      assert.ok(tokens.length<=161);
      for(let i=1; i<path.length; i++) {
        const {dx,dy} = moves.find(move=>move.token===tokens[i-1]);
        assert.deepEqual(path[i],[path[i-1][0]+dx,path[i-1][1]+dy]);
      }
      for(const [group,t] of [['A',hitA],['B',hitB]]) {
        const first=path.findIndex(([x,y])=>m.inside(x,y)===group);
        assert.equal(t,first<0?null:first);
      }
      if(core) assert.equal(m.distance(...path[core],target),0);
    }
  }
});

test('负对数路径概率恰好等于对称图长度加端点项', () => {
  const n = 4, env = model(n,'A'), base = model(n);
  const h = (x,y) => 15 ** (-env.distance(x,y,'A') / 2);
  function mu([x,y]) {
    const p = base.probabilities(x,y);
    const H = moves.reduce((s,m,i) => s + p[i]*h(x+m.dx,y+m.dy),0);
    return 3**x * h(x,y) * H;
  }
  for (let seed = 0; seed < 10; seed++) {
    const {path,tokens} = env.simulate(seededRandom(seed));
    let cost = 0, length = 0;
    for (let i=1; i<tokens.length; i++) {
      const j = moves.findIndex(m=>m.token===tokens[i]);
      const p = env.probabilities(...path[i])[j];
      const q = env.probabilities(...path[i+1])[j^1];
      cost -= Math.log(p);
      length -= Math.log(p*q)/2;
    }
    close(cost, length + Math.log(mu(path[1])/mu(path.at(-1)))/2);
  }
});
