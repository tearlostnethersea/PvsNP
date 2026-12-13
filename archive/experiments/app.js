'use strict';

const $ = id => document.getElementById(id);
const canvas = $('grid');
const ctx = canvas.getContext('2d');
const pairs = ['00', '01', '10', '11'];
const percent = p => (100 * p).toFixed(1) + '%';
const coordinates = ({x, y}) => '(' + x + ', ' + y + ')';
const newSeed = () => crypto.getRandomValues(new Uint32Array(1))[0];

let walk, seed, bias, path, records, counts;
let timer, maxX, maxY, view, zoom;

function pause() {
  clearInterval(timer);
  timer = null;
  $('playText').textContent = '开始';
  $('playIcon').setAttribute('d', 'M6 4l13 8-13 8z');
  $('step').disabled = false;
  $('status').textContent = walk?.current.step ? '已暂停' : '就绪';
}

function run() {
  clearInterval(timer);
  timer = setInterval(advance, 1000 / Number($('speed').value));
  $('playText').textContent = '暂停';
  $('playIcon').setAttribute('d', 'M6 4h4v16H6z M14 4h4v16h-4z');
  $('step').disabled = true;
  $('status').textContent = '运行中';
}

function reset() {
  pause();
  seed = $('seed').valueAsNumber;
  bias = $('bias').valueAsNumber;
  walk = LatticeWalk.create({seed, bias});
  records = [];
  counts = [0, 0, 0, 0];
  path = new Path2D();
  path.moveTo(0, 0);
  maxX = maxY = 0;
  zoom = null;
  $('status').textContent = '就绪';
  $('strength').value = bias.toFixed(2);
  $('stream').textContent = '每移动一步，记录落点新抽取的两位。';
  update();
}

function advance() {
  if (!timer) $('status').textContent = '单步';
  const entry = walk.next();
  records.push(entry);
  counts[Number.parseInt(entry.bits, 2)]++;
  path.lineTo(entry.x, entry.y);
  maxX = Math.max(maxX, Math.abs(entry.x));
  maxY = Math.max(maxY, Math.abs(entry.y));
  const stream = $('stream');
  if (entry.step === 1) stream.replaceChildren();
  const token = document.createElement('b');
  token.textContent = entry.bits;
  token.title = '第 ' + entry.step + ' 步　' + coordinates(entry);
  stream.append(token);
  if (stream.childElementCount > 50) stream.firstElementChild.remove();
  stream.scrollLeft = stream.scrollWidth;
  update();
}

function update() {
  const {step, bits, p} = walk.current;
  $('save').disabled = step === 0;
  $('count').textContent = step;
  $('position').textContent = coordinates(walk.current);
  $('bits').textContent = bits ?? '—';
  $('length').textContent = step * 2 + ' 位' + (step > 50 ? ' · 近 50 步' : '');
  ['px', 'py'].forEach((id, i) => {
    $(id).textContent = percent(p[i]);
    $(id + 'Bar').style.width = percent(p[i]);
  });
  counts.forEach((n, i) => $('n' + i).textContent = n);
  draw();
}

function draw() {
  const w = canvas.clientWidth, h = canvas.clientHeight;
  if (!w || !h) return;
  const dpr = window.devicePixelRatio || 1;
  const width = Math.round(w * dpr), height = Math.round(h * dpr);
  if (canvas.width !== width || canvas.height !== height) {
    canvas.width = width;
    canvas.height = height;
  }
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, w, h);
  const {x, y} = walk.current;
  const auto = Math.min(40, (w / 2 - 32) / (maxX + 1), (h / 2 - 32) / (maxY + 1));
  const scale = zoom ?? auto;
  // 全程模式保留原点，手动放大时跟随光量子。
  const ox = w / 2 - (zoom ? x * scale : 0);
  const oy = h / 2 + (zoom ? y * scale : 0);
  view = {scale, ox, oy};
  if (pointer) showTip(pointer);
  const stride = Math.max(1, Math.ceil(26 / scale));
  const pitch = stride * scale;
  const left = Math.ceil(-ox / pitch), right = Math.floor((w - ox) / pitch);
  const bottom = Math.ceil((oy - h) / pitch), top = Math.floor(oy / pitch);

  ctx.lineWidth = 1;
  ctx.strokeStyle = '#21394e';
  ctx.beginPath();
  for (let i = left; i <= right; i++) {
    ctx.moveTo(ox + i * pitch, 0);
    ctx.lineTo(ox + i * pitch, h);
  }
  for (let j = bottom; j <= top; j++) {
    ctx.moveTo(0, oy - j * pitch);
    ctx.lineTo(w, oy - j * pitch);
  }
  ctx.stroke();
  ctx.fillStyle = '#54728a';
  ctx.beginPath();
  for (let i = left; i <= right; i++) {
    for (let j = bottom; j <= top; j++) {
      const a = ox + i * pitch, b = oy - j * pitch;
      ctx.moveTo(a + 1.65, b);
      ctx.arc(a, b, 1.65, 0, 2 * Math.PI);
    }
  }
  ctx.fill();
  ctx.strokeStyle = '#7994ab';
  ctx.fillStyle = '#a7bfd4';
  ctx.font = '12px ui-monospace, monospace';
  ctx.beginPath();
  if (oy > 5 && oy < h - 5) {
    ctx.moveTo(0, oy); ctx.lineTo(w - 8, oy);
    ctx.lineTo(w - 15, oy - 4); ctx.moveTo(w - 8, oy); ctx.lineTo(w - 15, oy + 4);
    ctx.textAlign = 'left';
    for (let i = left; i <= right; i++) {
      const a = ox + i * pitch;
      if (i && i % 2 === 0 && a > 5 && a < w - 42) ctx.fillText(i * stride, a + 6, oy + 18);
    }
    ctx.fillText('x', w - 13, oy - 11);
  }
  if (ox > 5 && ox < w - 5) {
    ctx.moveTo(ox, h); ctx.lineTo(ox, 8);
    ctx.lineTo(ox - 4, 15); ctx.moveTo(ox, 8); ctx.lineTo(ox + 4, 15);
    ctx.textAlign = 'right';
    for (let j = bottom; j <= top; j++) {
      const b = oy - j * pitch;
      if (j && j % 2 === 0 && b > 26 && b < h - 20) ctx.fillText(j * stride, ox - 10, b + 17);
    }
    ctx.fillText('y', ox + 18, 16);
  }
  ctx.stroke();
  ctx.textAlign = 'right';
  ctx.fillText('O', ox - 10, oy + 18);

  ctx.save();
  ctx.translate(ox, oy);
  ctx.scale(scale, -scale);
  ctx.strokeStyle = '#47d8c1';
  ctx.lineJoin = ctx.lineCap = 'round';
  ctx.lineWidth = Math.min(3.5 / scale, 0.65);
  ctx.stroke(path);
  ctx.restore();

  const a = ox + x * scale, b = oy - y * scale;
  const glow = ctx.createRadialGradient(a, b, 4, a, b, 30);
  glow.addColorStop(0, '#ffbb46aa');
  glow.addColorStop(1, '#ffa62c00');
  ctx.fillStyle = glow;
  ctx.fillRect(a - 30, b - 30, 60, 60);
  ctx.strokeStyle = '#ffcf76';
  ctx.beginPath(); ctx.arc(a, b, 11, 0, Math.PI * 2); ctx.stroke();
  ctx.fillStyle = '#ffde8d';
  ctx.beginPath(); ctx.arc(a, b, 6, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = 'white';
  ctx.beginPath(); ctx.arc(a, b, 3, 0, Math.PI * 2); ctx.fill();
  canvas.setAttribute('aria-label', '第 ' + walk.current.step + ' 步，位置 ' + coordinates(walk.current)
    + '，每条网格线间隔 ' + stride + ' 个单位');
}

let pointer;
function showTip(event) {
  if (!view) return;
  const {scale, ox, oy} = view;
  const x = Math.round((event.offsetX - ox) / scale);
  const y = Math.round((oy - event.offsetY) / scale);
  const [px, py] = LatticeWalk.probabilities(x, y, bias);
  const tip = $('tip');
  tip.textContent = coordinates({x, y}) + '\n第一位为 1　' + percent(px) + '\n第二位为 1　' + percent(py);
  tip.hidden = false;
  tip.style.left = Math.min(event.offsetX + 14, canvas.clientWidth - tip.offsetWidth - 6) + 'px';
  tip.style.top = Math.min(event.offsetY + 14, canvas.clientHeight - tip.offsetHeight - 6) + 'px';
}
canvas.onpointermove = event => {
  pointer = {offsetX: event.offsetX, offsetY: event.offsetY};
  showTip(pointer);
};
canvas.onpointerleave = () => {
  pointer = null;
  $('tip').hidden = true;
};

function exportData() {
  const rows = ['seed,bias,step,direction,x,y,p1,p2,bit1,bit2'];
  for (const {step, direction, x, y, p, bits} of records) {
    rows.push([seed, bias, step, direction, x, y, ...p, ...bits].join(','));
  }
  const link = document.createElement('a');
  link.href = URL.createObjectURL(new Blob([rows.join('\r\n')], {type: 'text/csv'}));
  link.download = 'walk-' + seed + '-' + records.length + '.csv';
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
}

$('totals').innerHTML = pairs.map((bits, i) =>
  '<span><b>' + bits + '</b><span id="n' + i + '"></span></span>').join('');
$('play').onclick = () => timer ? pause() : run();
$('step').onclick = advance;
$('reset').onclick = () => {
  $('seed').value = seed;
  reset();
};
$('save').onclick = exportData;
$('speed').oninput = () => {
  $('rate').value = $('speed').value + ' 步/秒';
  if (timer) run();
};
$('bias').oninput = reset;
$('seed').onchange = () => {
  if (!$('seed').reportValidity()) {
    $('seed').value = seed;
    return;
  }
  reset();
};
$('randomize').onclick = () => {
  $('seed').value = newSeed();
  reset();
};
$('minus').onclick = () => { zoom = Math.max(Math.min(1, view.scale), view.scale / 1.4); draw(); };
$('plus').onclick = () => { zoom = Math.min(90, view.scale * 1.4); draw(); };
$('fit').onclick = () => { zoom = null; draw(); };
$('speed').oninput();
$('seed').value = newSeed();
reset();
new ResizeObserver(draw).observe(canvas);
