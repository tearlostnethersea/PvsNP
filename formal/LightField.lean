import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Local probability, the drift metric and proper clocks
Coordinates (t,x,y), and c = 1. All probability and metric data are local.
The clock interpretation applies only to causal velocities. In particular,
a negative radicand must not be interpreted as a stopped clock.
-/
noncomputable section
open MeasureTheory

namespace LightField

structure Law where
  r : ℝ
  l : ℝ
  u : ℝ
  d : ℝ
  nonneg : 0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ u ∧ 0 ≤ d
  total : r + l + u + d = 1

def bx (p : Law) := p.r - p.l
def byVel (p : Law) := p.u - p.d
def horizontal (p : Law) := p.r + p.l

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- Lapse a, with the drift as the coordinate velocity of a normal observer. -/
def metric (p : Law) (a : ℝ) : Mat :=
  !![bx p ^ 2 + byVel p ^ 2 - a ^ 2, -bx p, -byVel p;
     -bx p, 1, 0;
     -byVel p, 0, 1]

def base (p : Law) := metric p 1

def form (g : Mat) (t x y : ℝ) : ℝ :=
  dotProduct ![t,x,y] (g.mulVec ![t,x,y])

theorem symmetric (p : Law) (a : ℝ) : (metric p a).transpose = metric p a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem determinant (p : Law) (a : ℝ) : (metric p a).det = -(a ^ 2) := by
  simp [Matrix.det_fin_three, metric]
  ring

theorem normalForm (p : Law) (a t x y : ℝ) :
    form (metric p a) t x y =
      -(a*t)^2 + (x - bx p*t)^2 + (y - byVel p*t)^2 := by
  simp [form, metric, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The linear change of coordinates in normalForm has an explicit inverse. -/
theorem normalInverse (p : Law) {a : ℝ} (ha : 0 < a) (t x y : ℝ) :
    let u := a*t
    let v := x - bx p*t
    let w := y - byVel p*t
    (u/a, v + bx p*(u/a), w + byVel p*(u/a)) = (t,x,y) := by
  dsimp
  rw [mul_div_cancel_left₀ _ ha.ne']
  simp

/-- The unmodified quadratic form determines exactly the two drift components. -/
theorem baseEqIff (p q : Law) :
    base p = base q ↔ bx p = bx q ∧ byVel p = byVel q := by
  constructor
  · intro h
    have hx := congrArg (fun g : Mat => g 0 1) h
    have hy := congrArg (fun g : Mat => g 0 2) h
    exact ⟨neg_injective (show -bx p = -bx q from hx),
           neg_injective (show -byVel p = -byVel q from hy)⟩
  · rintro ⟨hx, hy⟩
    simp [base, metric, hx, hy]

def causal (g : Mat) (x y : ℝ) : Prop := form g 1 x y ≤ 0

def rate (g : Mat) (x y : ℝ) : ℝ := Real.sqrt (-form g 1 x y)

theorem rateSquared (g : Mat) (x y : ℝ) (h : causal g x y) :
    (rate g x y)^2 = -form g 1 x y :=
  Real.sq_sqrt (neg_nonneg.mpr h)

theorem normalRate (p : Law) {a : ℝ} (ha : 0 < a) :
    rate (metric p a) (bx p) (byVel p) = a := by
  simp [rate, normalForm, Real.sqrt_sq ha.le]

theorem driftClock (p : Law) : rate (base p) (bx p) (byVel p) = 1 :=
  normalRate p zero_lt_one

theorem rateBound (p : Law) (x y : ℝ) : rate (base p) x y ≤ 1 := by
  rw [rate, base, normalForm, Real.sqrt_le_left zero_le_one]
  nlinarith [sq_nonneg (x - bx p), sq_nonneg (y - byVel p)]

theorem maxIffDrift (p : Law) (x y : ℝ) :
    rate (base p) x y = 1 ↔ x = bx p ∧ y = byVel p := by
  constructor
  · intro h
    rw [rate, base, normalForm, Real.sqrt_eq_one] at h
    constructor <;> nlinarith [sq_nonneg (x - bx p), sq_nonneg (y - byVel p)]
  · rintro ⟨rfl, rfl⟩
    exact driftClock p

/-! ## Distinguish the velocities being compared. -/

/-- At the same event, compare coordinate velocities (0,s) and (0,-s). -/
theorem oppositeDifference (p : Law) (s : ℝ)
    (up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    rate (base p) 0 s ^ 2 - rate (base p) 0 (-s) ^ 2 =
      4*s*(p.u-p.d) := by
  rw [rateSquared _ _ _ up, rateSquared _ _ _ down, base, normalForm, normalForm]
  unfold byVel
  ring

theorem fasterIff (p : Law) {s : ℝ} (hs : 0 < s)
    (_up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    rate (base p) 0 (-s) < rate (base p) 0 s ↔ p.d < p.u := by
  rw [rate, rate, Real.sqrt_lt_sqrt_iff (neg_nonneg.mpr down)]
  rw [base, normalForm, normalForm]
  unfold byVel
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h')]
  · intro h
    nlinarith [mul_pos hs (sub_pos.mpr h)]

/-- If both velocities have coordinate speed 1, causality forces zero drift. -/
theorem unitSpeedObstruction (p : Law)
    (up : causal (base p) 0 1) (down : causal (base p) 0 (-1)) :
    bx p = 0 ∧ byVel p = 0 := by
  rw [causal, base, normalForm] at up down
  constructor <;> nlinarith [sq_nonneg (bx p), sq_nonneg (byVel p)]

theorem nullRate (g : Mat) (x y : ℝ) (h : form g 1 x y = 0) :
    rate g x y = 0 := by simp [rate, h]

/-- A non-vacuous 9:1 law and two timelike observers. -/
def up90 : Law := ⟨0,0,9/10,1/10,by norm_num,by norm_num⟩

theorem ninetyTen :
    form (base up90) 1 0 (1/10) = -(51/100) ∧
    form (base up90) 1 0 (-(1/10)) = -(19/100) ∧
    rate (base up90) 0 (1/10) = Real.sqrt (51/100) ∧
    rate (base up90) 0 (-(1/10)) = Real.sqrt (19/100) := by
  norm_num [rate, base, normalForm, bx, byVel, up90]

/-! ## Proper time on a given interval. A time-dependent p is already
the pullback of the probability field to the observer's path. -/

def elapsed (T : ℝ) (g : ℝ → Mat) (x y : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, rate (g t) (x t) (y t)

theorem normalElapsed (T : ℝ) (p : ℝ → Law) (a : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (_hi : IntervalIntegrable a volume 0 T) :
    elapsed T (fun t => metric (p t) (a t)) (fun t => bx (p t)) (fun t => byVel (p t)) =
      ∫ t in (0 : ℝ)..T, a t := by
  have e : (fun t => rate (metric (p t) (a t)) (bx (p t)) (byVel (p t))) = a :=
    funext (fun t => normalRate (p t) (ha t))
  unfold elapsed
  rw [e]

theorem driftElapsed (T : ℝ) (p : ℝ → Law) :
    elapsed T (fun t => base (p t)) (fun t => bx (p t)) (fun t => byVel (p t)) = T := by
  simp [elapsed, driftClock, intervalIntegral.integral_const]

theorem elapsedUpper {T : ℝ} (hT : 0 ≤ T) (p : ℝ → Law) (x y : ℝ → ℝ)
    (hi : IntervalIntegrable (fun t => rate (base (p t)) (x t) (y t)) volume 0 T) :
    elapsed T (fun t => base (p t)) x y ≤ T := by
  calc
    _ ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hT hi intervalIntegrable_const
        (fun t _ => rateBound (p t) (x t) (y t))
    _ = T := by simp

theorem homogeneousFasterIff (p : Law) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    elapsed T (fun _ => base p) (fun _ => 0) (fun _ => -s) <
    elapsed T (fun _ => base p) (fun _ => 0) (fun _ => s) ↔ p.d < p.u := by
  simp only [elapsed, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_lt_mul_iff_of_pos_left hT]
  exact fasterIff p hs up down

/-! ## What drift alone cannot determine. -/

def h90 : Law := ⟨9/20,9/20,1/20,1/20,by norm_num,by norm_num⟩
def h10 : Law := ⟨1/20,1/20,9/20,9/20,by norm_num,by norm_num⟩

theorem collision :
    base h90 = base h10 ∧ horizontal h90 = 9/10 ∧ horizontal h10 = 1/10 := by
  norm_num [baseEqIff, horizontal, bx, byVel, h90, h10]

theorem noRecovery :
    ¬ ∃ f : Mat → ℝ, ∀ p : Law, f (base p) = horizontal p := by
  rintro ⟨f,h⟩
  have e := congrArg f collision.1
  rw [h, h, collision.2.1, collision.2.2] at e
  norm_num at e

/-- Even knowing the full base metric does not fix the next probability
of flipping a label that changes on horizontal moves. -/
theorem noUniqueLaw : ¬ Function.Injective base := by
  intro h
  have e := congrArg horizontal (h collision.1)
  rw [collision.2.1, collision.2.2] at e
  norm_num at e

/-- In a field that varies with time, the same law must apply to both
observers at each t for this sufficient criterion. -/
theorem variableFaster (p : ℝ → Law) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (up : ∀ t ∈ Set.Icc 0 T, causal (base (p t)) 0 s)
    (down : ∀ t ∈ Set.Icc 0 T, causal (base (p t)) 0 (-s))
    (cu : ContinuousOn (fun t => rate (base (p t)) 0 s) (Set.Icc 0 T))
    (cd : ContinuousOn (fun t => rate (base (p t)) 0 (-s)) (Set.Icc 0 T))
    (pref : ∀ t ∈ Set.Icc 0 T, (p t).d < (p t).u) :
    elapsed T (fun t => base (p t)) (fun _ => 0) (fun _ => -s) <
    elapsed T (fun t => base (p t)) (fun _ => 0) (fun _ => s) := by
  have point : ∀ t ∈ Set.Icc 0 T,
      rate (base (p t)) 0 (-s) < rate (base (p t)) 0 s :=
    fun t ht => (fasterIff (p t) hs (up t ht) (down t ht)).mpr (pref t ht)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT cd cu
    (fun t ht => (point t ⟨ht.1.le, ht.2⟩).le)
    ⟨0, ⟨le_rfl, hT.le⟩, point 0 ⟨le_rfl, hT.le⟩⟩

/-! ## Optional extra modelling postulate, separate from the unit-lapse theorem.
We choose the horizontal mass as a third scalar. Only for positive mass
is this a nondegenerate metric. The selection of this axis is not canonical. -/

def encoded (p : Law) : Mat := metric p (horizontal p)

theorem encodedClock (p : Law) (hp : 0 < horizontal p) :
    rate (encoded p) (bx p) (byVel p) = horizontal p := normalRate p hp

theorem encodedNondegenerate (p : Law) (hp : 0 < horizontal p) :
    (encoded p).det ≠ 0 := by
  rw [encoded, determinant]
  exact neg_ne_zero.mpr (pow_ne_zero 2 hp.ne')

theorem lawExt {p q : Law} (hx : bx p = bx q) (hy : byVel p = byVel q)
    (hh : horizontal p = horizontal q) : p = q := by
  unfold bx at hx
  unfold byVel at hy
  unfold horizontal at hh
  have hr : p.r = q.r := by linarith
  have hl : p.l = q.l := by linarith
  have hu : p.u = q.u := by linarith [p.total, q.total]
  have hd : p.d = q.d := by linarith [p.total, q.total]
  cases p
  cases q
  simp_all

theorem encodedInjective (p q : Law) (hp : 0 < horizontal p) (hq : 0 < horizontal q) :
    encoded p = encoded q ↔ p = q := by
  refine ⟨fun h => ?_, congrArg encoded⟩
  have hx : bx p = bx q :=
    neg_injective (show -bx p = -bx q from congrArg (fun g : Mat => g 0 1) h)
  have hy : byVel p = byVel q :=
    neg_injective (show -byVel p = -byVel q from congrArg (fun g : Mat => g 0 2) h)
  apply lawExt hx hy
  rw [← encodedClock p hp, ← encodedClock q hq, h, hx, hy]

theorem encodedGap (T : ℝ) (p q : ℝ → Law)
    (hp : ∀ t, 0 < horizontal (p t)) (hq : ∀ t, 0 < horizontal (q t))
    (ip : IntervalIntegrable (fun t => horizontal (p t)) volume 0 T)
    (iq : IntervalIntegrable (fun t => horizontal (q t)) volume 0 T) :
    elapsed T (fun t => encoded (p t)) (fun t => bx (p t)) (fun t => byVel (p t)) -
    elapsed T (fun t => encoded (q t)) (fun t => bx (q t)) (fun t => byVel (q t)) =
    ∫ t in (0 : ℝ)..T, horizontal (p t) - horizontal (q t) := by
  unfold encoded
  rw [normalElapsed T p _ hp ip, normalElapsed T q _ hq iq,
    intervalIntegral.integral_sub ip iq]

/-! ## Two directions: the metric determines the law and two arrival
readings determine it too. Fix the time coordinate and synchronize two
stationary receivers at t=0. These readings are not null proper times. -/

structure Vertical (p : Law) : Prop where
  right : p.r = 0
  left : p.l = 0
  up : 0 < p.u
  down : 0 < p.d

theorem Vertical.sum {p : Law} (h : Vertical p) : p.u + p.d = 1 := by
  linarith [h.right, h.left, p.total]

theorem verticalMetricIff {p q : Law} (hp : Vertical p) (hq : Vertical q) :
    base p = base q ↔ p = q := by
  refine ⟨fun e => ?_, congrArg base⟩
  obtain ⟨hx, hy⟩ := (baseEqIff p q).mp e
  apply lawExt hx hy
  simp [horizontal, hp.right, hp.left, hq.right, hq.left]

theorem nullDirections {p : Law} (h : Vertical p) (v : ℝ) :
    form (base p) 1 0 v = 0 ↔ v = 2*p.u ∨ v = -(2*p.d) := by
  have fac : form (base p) 1 0 v = (v - 2*p.u) * (v + 2*p.d) := by
    rw [base, normalForm]
    unfold bx byVel
    rw [h.right, h.left, show p.d = 1 - p.u by linarith [h.sum]]
    ring
  rw [fac, mul_eq_zero, sub_eq_zero, ← sub_neg_eq_add, sub_eq_zero]

theorem stationaryTimelike {p : Law} (h : Vertical p) :
    form (base p) 1 0 0 = -(4*p.u*p.d) ∧ 0 < rate (base p) 0 0 := by
  have f : form (base p) 1 0 0 = -(4*p.u*p.d) := by
    rw [base, normalForm]
    unfold bx byVel
    rw [h.right, h.left, show p.d = 1 - p.u by linarith [h.sum]]
    ring
  refine ⟨f, ?_⟩
  rw [rate, f, neg_neg]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) h.up) h.down)

/-- Straight rays at coordinate velocities 2u and -2d hit the two receivers. -/
theorem hitReceivers {p : Law} (h : Vertical p) (D : ℝ) :
    2*p.u * (D/(2*p.u)) = D ∧ -(2*p.d) * (D/(2*p.d)) = -D := by
  have hu : 0 < 2*p.u := mul_pos two_pos h.up
  have hd : 0 < 2*p.d := mul_pos two_pos h.down
  rw [mul_div_cancel₀ _ hu.ne', neg_mul, mul_div_cancel₀ _ hd.ne']
  exact ⟨rfl, rfl⟩

def reading (p : Law) (D mass : ℝ) :=
  elapsed (D / (2*mass)) (fun _ => base p) (fun _ => 0) (fun _ => 0)

def readings (p : Law) (D : ℝ) := (reading p D p.u, reading p D p.d)

theorem readingFormula (p : Law) (D m : ℝ) :
    reading p D m = D/(2*m) * rate (base p) 0 0 := by
  simp [reading, elapsed, intervalIntegral.integral_const]

theorem readingsPositive {p : Law} (h : Vertical p) {D : ℝ} (hD : 0 < D) :
    0 < (readings p D).1 ∧ 0 < (readings p D).2 := by
  simp only [readings, readingFormula]
  exact ⟨mul_pos (div_pos hD (mul_pos two_pos h.up)) (stationaryTimelike h).2,
         mul_pos (div_pos hD (mul_pos two_pos h.down)) (stationaryTimelike h).2⟩

theorem readingBalance {p : Law} (h : Vertical p) (D : ℝ) :
    (readings p D).1 * p.u = (readings p D).2 * p.d := by
  simp only [readings, readingFormula]
  field_simp [h.up.ne', h.down.ne']
  ring

theorem recoverUp {p : Law} (h : Vertical p) {D : ℝ} (hD : 0 < D) :
    (readings p D).2 / ((readings p D).1 + (readings p D).2) = p.u := by
  obtain ⟨a,b⟩ := readingsPositive h hD
  apply (div_eq_iff (add_pos a b).ne').mpr
  nlinarith [readingBalance h D, congrArg (fun x => (readings p D).2 * x) h.sum]

theorem verticalEquivalence {p q : Law} (hp : Vertical p) (hq : Vertical q)
    {D : ℝ} (hD : 0 < D) :
    (p = q ↔ base p = base q) ∧ (base p = base q ↔ readings p D = readings q D) := by
  refine ⟨(verticalMetricIff hp hq).symm, ?_⟩
  rw [verticalMetricIff hp hq]
  refine ⟨fun e => e ▸ rfl, fun e => ?_⟩
  have hu := recoverUp hp hD
  rw [e, recoverUp hq hD] at hu
  have hd : p.d = q.d := by linarith [hp.sum, hq.sum]
  apply (verticalMetricIff hp hq).mp
  simp [baseEqIff, bx, byVel, hp.right, hp.left, hq.right, hq.left, hu, hd]

theorem nineFoldArrival (D : ℝ) :
    (readings up90 D).2 = 9 * (readings up90 D).1 := by
  have h : Vertical up90 := by constructor <;> norm_num [up90]
  have e := readingBalance h D
  rw [show up90.u = 9/10 by rfl, show up90.d = 1/10 by rfl] at e
  linarith

theorem readingProduct {p : Law} (h : Vertical p) (D : ℝ) :
    (readings p D).1 * (readings p D).2 = D^2 := by
  have f := (stationaryTimelike h).1
  have hc : causal (base p) 0 0 := by
    rw [causal, f]
    exact neg_nonpos.mpr (mul_pos (mul_pos (by norm_num) h.up) h.down).le
  have hr := rateSquared _ _ _ hc
  rw [f, neg_neg] at hr
  simp only [readings, readingFormula]
  field_simp [h.up.ne', h.down.ne']
  linear_combination D^2 * hr

/-- Signed arrival gap; a positive value means the upper signal arrived first. -/
def gap (p : Law) (D : ℝ) := (readings p D).2 - (readings p D).1

theorem gapRecoversReadings {p : Law} (hp : Vertical p) {D : ℝ} (hD : 0 < D) :
    Real.sqrt (gap p D ^ 2 + 4*D^2) = (readings p D).1 + (readings p D).2 := by
  obtain ⟨a,b⟩ := readingsPositive hp hD
  have h : gap p D ^ 2 + 4*D^2 = ((readings p D).1 + (readings p D).2)^2 := by
    unfold gap
    nlinarith [readingProduct hp D]
  rw [h, Real.sqrt_sq (add_pos a b).le]

theorem probabilityMetricGap {p q : Law} (hp : Vertical p) (hq : Vertical q)
    {D : ℝ} (hD : 0 < D) :
    (p = q ↔ base p = base q) ∧ (base p = base q ↔ gap p D = gap q D) := by
  have eqv := verticalEquivalence hp hq hD
  refine ⟨eqv.1, ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [gap, gap, eqv.2.mp e]
  · apply eqv.2.mpr
    have hs := gapRecoversReadings hp hD
    rw [e, gapRecoversReadings hq hD] at hs
    unfold gap at e
    apply Prod.ext <;> linarith

/-- Explicit inverse on the image, using D and the signed gap alone. -/
theorem recoverFromGap {p : Law} (hp : Vertical p) {D : ℝ} (hD : 0 < D) :
    (1 + gap p D / Real.sqrt (gap p D ^ 2 + 4*D^2)) / 2 = p.u := by
  rw [gapRecoversReadings hp hD, ← recoverUp hp hD]
  obtain ⟨a,b⟩ := readingsPositive hp hD
  unfold gap
  field_simp [(add_pos a b).ne']
  ring

/-! ## A second measurement: proper clock differences at opposite speeds.
The clock velocities must be admissible in both fields being compared. -/

def clockDiff (p : Law) (s : ℝ) :=
  rate (base p) 0 s - rate (base p) 0 (-s)

def clockSum (p : Law) (s : ℝ) :=
  rate (base p) 0 s + rate (base p) 0 (-s)

theorem clockProduct (p : Law) (s : ℝ)
    (up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    clockDiff p s * clockSum p s = 4*s*byVel p := by
  rw [clockDiff, clockSum, byVel, ← oppositeDifference p s up down]
  ring

theorem clockSquares {p : Law} (hp : Vertical p) (s : ℝ)
    (up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    clockSum p s ^ 2 + clockDiff p s ^ 2 = 4*(1 - s^2 - byVel p ^ 2) := by
  have a := rateSquared _ _ _ up
  have b := rateSquared _ _ _ down
  rw [base, normalForm, bx, hp.right, hp.left] at a b
  unfold clockSum clockDiff base
  linear_combination 2*a + 2*b

theorem clockSumIdentity {p : Law} (hp : Vertical p) (s : ℝ)
    (up : causal (base p) 0 s) (down : causal (base p) 0 (-s)) :
    ((2*s)^2 + clockDiff p s ^ 2) * clockSum p s ^ 2 =
      (2*s)^2 * (4*(1 - s^2) - clockDiff p s ^ 2) := by
  have h : (clockDiff p s * clockSum p s)^2 = (4*s*byVel p)^2 :=
    congrArg (fun x : ℝ => x^2) (clockProduct p s up down)
  linear_combination h + (2*s)^2 * clockSquares hp s up down

theorem probabilityMetricClock {p q : Law} (hp : Vertical p) (hq : Vertical q)
    {s : ℝ} (hs : 0 < s)
    (pu : causal (base p) 0 s) (pd : causal (base p) 0 (-s))
    (qu : causal (base q) 0 s) (qd : causal (base q) 0 (-s)) :
    (p = q ↔ base p = base q) ∧
    (base p = base q ↔ clockDiff p s = clockDiff q s) := by
  refine ⟨(verticalMetricIff hp hq).symm, ⟨fun h => ?_, fun e => ?_⟩⟩
  · rw [clockDiff, clockDiff, h]
  have h := clockSumIdentity hp s pu pd
  rw [e, ← clockSumIdentity hq s qu qd] at h
  have pos := add_pos_of_pos_of_nonneg (pow_pos (mul_pos two_pos hs) 2)
    (sq_nonneg (clockDiff q s))
  have eq := mul_left_cancel₀ pos.ne' h
  have nn (r : Law) : 0 ≤ clockSum r s :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have sumEq : clockSum p s = clockSum q s := by
    rw [← Real.sqrt_sq (nn p), eq, Real.sqrt_sq (nn q)]
  have k := clockProduct p s pu pd
  rw [e, sumEq, clockProduct q s qu qd] at k
  exact (baseEqIff p q).mpr ⟨by simp [bx, hp.right, hp.left, hq.right, hq.left],
    (mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 4) hs).ne' k).symm⟩

theorem accumulatedDiff (p : Law) (s T : ℝ) :
    elapsed T (fun _ => base p) (fun _ => 0) (fun _ => s) -
    elapsed T (fun _ => base p) (fun _ => 0) (fun _ => -s) = T * clockDiff p s := by
  simp [elapsed, clockDiff, intervalIntegral.integral_const, mul_sub]

theorem admissibleIff {p : Law} (h : Vertical p) {s : ℝ} (hs : 0 < s) :
    causal (base p) 0 s ∧ causal (base p) 0 (-s) ↔ s ≤ 2*p.u ∧ s ≤ 2*p.d := by
  have crit (v : ℝ) : causal (base p) 0 v ↔ -(2*p.d) ≤ v ∧ v ≤ 2*p.u := by
    rw [causal, base, normalForm, bx, h.left, h.right, byVel]
    constructor
    · intro a
      constructor <;> nlinarith [h.sum, sq_nonneg (v - (p.u-p.d) - 1),
        sq_nonneg (v - (p.u-p.d) + 1)]
    · rintro ⟨a,b⟩
      have c : 0 ≤ 1 - (v - (p.u-p.d)) := by linarith [h.sum]
      have d : 0 ≤ 1 + (v - (p.u-p.d)) := by linarith [h.sum]
      nlinarith [mul_nonneg c d]
  rw [crit, crit]
  constructor
  · rintro ⟨⟨_,a⟩,b,_⟩
    exact ⟨a, by linarith⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by linarith, a⟩, by linarith, by linarith⟩

def timeDiff (p : Law) (s T : ℝ) :=
  elapsed T (fun _ => base p) (fun _ => 0) (fun _ => s) -
  elapsed T (fun _ => base p) (fun _ => 0) (fun _ => -s)

/-- Equality of laws, equality of metric matrices and equality of the
signed proper time difference are equivalent in this calibrated family. -/
theorem probabilityMetricTime {p q : Law} (hp : Vertical p) (hq : Vertical q)
    {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    (pu : s ≤ 2*p.u) (pd : s ≤ 2*p.d) (qu : s ≤ 2*q.u) (qd : s ≤ 2*q.d) :
    (p = q ↔ base p = base q) ∧
    (base p = base q ↔ timeDiff p s T = timeDiff q s T) := by
  obtain ⟨a,b⟩ := (admissibleIff hp hs).mpr ⟨pu,pd⟩
  obtain ⟨c,d⟩ := (admissibleIff hq hs).mpr ⟨qu,qd⟩
  rw [timeDiff, timeDiff, accumulatedDiff, accumulatedDiff, mul_right_inj' hT.ne']
  exact probabilityMetricClock hp hq hs a b c d

end LightField
