import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TokenFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Local identities for the angular coordinate construction and the
finite-budget test. The global smooth interpolation is proved in the note. -/
noncomputable section
open MeasureTheory
namespace ContinuousFlow

/-- f = ∂u A, a = ∂r A. The angular component of a ray with dr/dt=1. -/
def drift (a f : ℝ) := -a / f

/-- Angular chart with positive angular scale R. In the plane R = 2πr. -/
def form (f a R dt dr du : ℝ) :=
  f^2 * (-dt^2 + dr^2 + R^2*(a*dr + f*du)^2)

theorem label_transport {f : ℝ} (hf : 0 < f) (a : ℝ) :
    a + f * drift a f = 0 := by
  rw [drift, mul_div_cancel₀ _ hf.ne', add_neg_cancel]

theorem null_ray {f : ℝ} (hf : 0 < f) (a R : ℝ) :
    form f a R 1 1 (drift a f) = 0 := by
  simp [form, label_transport hf a]

theorem stationary_rate {f : ℝ} (hf : 0 < f) (a R : ℝ) :
    Real.sqrt (-form f a R 1 0 0) = f := by
  simp [form, Real.sqrt_sq hf.le]

theorem invert_frame {f R : ℝ} (hf : 0 < f) (hR : 0 < R) (a dt dr du : ℝ) :
    let t := f*dt
    let r := f*dr
    let u := f*R*(a*dr+f*du)
    (t/f, r/f, (u/(f*R)-a*(r/f))/f) = (dt,dr,du) := by
  dsimp
  rw [mul_div_cancel_left₀ _ hf.ne', mul_div_cancel_left₀ _ hf.ne',
    mul_div_cancel_left₀ _ (mul_pos hf hR).ne', add_sub_cancel_left,
    mul_div_cancel_left₀ _ hf.ne']

/-- At a fixed event, the two supplied partial derivatives are the
same mixed derivative. Their equality is assumed, not inferred from C². -/
theorem conservation (f a : ℝ → ℝ → ℝ) (r u mixed : ℝ)
    (hf : ∀ z, 0 < f r z)
    (fr : HasDerivAt (fun s => f s u) mixed r)
    (au : HasDerivAt (fun z => a r z) mixed u) :
    deriv (fun s => f s u) r +
      deriv (fun z => f r z * drift (a r z) (f r z)) u = 0 := by
  have e : (fun z => f r z * drift (a r z) (f r z)) = fun z => -a r z := by
    funext z
    rw [drift, mul_div_cancel₀ _ (hf z).ne']
  rw [e, fr.deriv, au.neg.deriv, add_neg_cancel]

/-- The time-dependent pulse has the same continuity law in density coordinates. -/
theorem pulse_conservation (f a : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (t r u mixed dw : ℝ)
    (hf : ∀ z, 0 < f r z)
    (fr : HasDerivAt (fun s => f s u) mixed r)
    (au : HasDerivAt (fun z => a r z) mixed u)
    (hw : HasDerivAt w dw (t-r)) :
    deriv (fun q => w (q-r) * f r u) t +
    deriv (fun s => w (t-s) * f s u) r +
    deriv (fun z => w (t-r) * (f r z * drift (a r z) (f r z))) u = 0 := by
  have e : (fun z => w (t-r) * (f r z * drift (a r z) (f r z))) =
      fun z => w (t-r) * (-a r z) := by
    funext z
    rw [drift, mul_div_cancel₀ _ (hf z).ne']
  have ht := (hw.comp t ((hasDerivAt_id' t).sub_const r)).mul_const (f r u)
  have hr := (hw.comp r ((hasDerivAt_id' r).const_sub t)).mul fr
  have hu := au.neg.const_mul (w (t-r))
  simp only [Function.comp_def] at ht hr
  rw [e, ht.deriv, hr.deriv, hu.deriv]
  ring

/-- With interpolated cumulative endpoints, a geometric screen gives
exactly the same token choice as the original phase construction. -/
theorem screen_choice {H : Type} {m : ℕ} (P : TokenFlow.Law H m) (h : H)
    (l w : ℝ) (i : Fin m) (F : ℝ → ℝ) (x y u : ℝ) (mono : StrictMono F)
    (left : F x = TokenFlow.start P h l w i)
    (right : F y = TokenFlow.start P h l w i + TokenFlow.clock P h i w) :
    u ∈ Set.Ico x y ↔ F u ∈ TokenFlow.slot P h l w i := by
  rw [TokenFlow.slot, ← right, ← left, Set.mem_Ico, Set.mem_Ico, mono.le_iff_le, mono.lt_iff_lt]

theorem recover_branch {H : Type} {m : ℕ} (P : TokenFlow.Law H m) (h : H)
    (l w : ℝ) (hw : 0 < w) (i : Fin m) (F : ℝ → ℝ) (x y : ℝ)
    (left : F x = TokenFlow.start P h l w i)
    (right : F y = TokenFlow.start P h l w i + TokenFlow.clock P h i w) :
    (F y - F x)/w = P.p h i := by
  rw [right, left, add_sub_cancel_left, TokenFlow.clock, mul_div_cancel_right₀ _ hw.ne']

def success (Φ : ℝ) (R : ℕ) := 1 - (1-Φ)^R

theorem upper {Φ : ℝ} (hi : Φ ≤ 1) (R : ℕ) :
    success Φ R ≤ (R:ℝ) * Φ := by
  have a := one_add_mul_le_pow (a := -Φ) (by linarith) R
  rw [← sub_eq_add_neg] at a
  unfold success
  linarith

theorem lower {Φ : ℝ} (hi : Φ ≤ 1) (R : ℕ) :
    1 - Real.exp (-((R:ℝ)*Φ)) ≤ success Φ R := by
  rw [success, ← mul_neg, Real.exp_nat_mul]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (sub_nonneg.mpr hi)
  linarith [Real.add_one_le_exp (-Φ)]

theorem adequate {Φ : ℝ} (hi : Φ ≤ 1) {R : ℕ} (budget : Real.log 3 ≤ (R:ℝ)*Φ) :
    2/3 ≤ success Φ R := by
  have e : Real.exp (-((R:ℝ)*Φ)) ≤ Real.exp (-Real.log 3) :=
    Real.exp_le_exp.mpr (neg_le_neg budget)
  rw [Real.exp_neg (Real.log 3), Real.exp_log (by norm_num : (0:ℝ) < 3)] at e
  linarith [lower hi R]

theorem inadequate {Φ : ℝ} (hi : Φ ≤ 1) {R : ℕ}
    (budget : (R:ℝ)*Φ < 2/3) : success Φ R < 2/3 :=
  lt_of_le_of_lt (upper hi R) budget

/-- Cell width L, prescribed mass q, integral B of a smooth cutoff. -/
def profile (L q B z : ℝ) := 1 + (q-L)/B * z

theorem profile_positive {L q B z : ℝ} (hb : 0 < B) (wide : L-q < B)
    (lo : 0 ≤ z) (hi : z ≤ 1) : 0 < profile L q B z := by
  have h : -1 < (q-L)/B := (lt_div_iff₀ hb).mpr (by linarith)
  unfold profile
  by_cases e : z = 0
  · simp [e]
  have t := mul_lt_mul_of_pos_right h (lt_of_le_of_ne lo (Ne.symm e))
  linarith

theorem profile_integral {x y q B : ℝ} (χ : ℝ → ℝ) (hb : 0 < B)
    (hint : IntervalIntegrable χ volume x y) (mass : (∫ u in x..y, χ u) = B) :
    (∫ u in x..y, profile (y-x) q B (χ u)) = q := by
  unfold profile
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, mass,
    div_mul_cancel₀ _ hb.ne', smul_eq_mul]
  ring

/-- A stationary clock array measures the token probability by integrating
its rate with respect to the fixed reference angle and dividing by parent mass. -/
theorem clock_share {H : Type} {m : ℕ} (P : TokenFlow.Law H m) (h : H)
    (l w : ℝ) (hw : 0 < w) (i : Fin m) (F f : ℝ → ℝ) (x y : ℝ)
    (hd : ∀ z ∈ Set.uIcc x y, HasDerivAt F (f z) z)
    (hint : IntervalIntegrable f volume x y)
    (left : F x = TokenFlow.start P h l w i)
    (right : F y = TokenFlow.start P h l w i + TokenFlow.clock P h i w) :
    (∫ u in x..y, f u)/w = P.p h i := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  exact recover_branch P h l w hw i F x y left right

end ContinuousFlow
