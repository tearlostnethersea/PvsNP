import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Directional measurements of an arbitrary probability law
For a compact direction set, the discounted dot-product kernel separates
probability laws even if the readings have an unknown additive offset.
The kernel uses all orders of directional moments. No discreteness assumption.
-/
noncomputable section
open ContinuousMap MeasureTheory

namespace AllDirections
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}

abbrev Obs (X : Type) [TopologicalSpace X] := C(X, ℝ)
abbrev PairObs (X : Type) [TopologicalSpace X] := C(X, C(X, ℝ))

def rankOne (f : Obs X) : PairObs X :=
  ⟨fun x => f x • f, f.continuous.smul continuous_const⟩

def dot (u : Fin d → Obs X) : PairObs X :=
  (1/4 : ℝ) • ∑ i, rankOne (u i)

def energy (L : Obs X →L[ℝ] ℝ) : PairObs X →L[ℝ] ℝ :=
  L.comp (L.compLeftContinuousCompact X)

lemma rankOne_eval (L : Obs X →L[ℝ] ℝ) (f : Obs X) :
    energy L (rankOne f) = L f ^ 2 := by
  have h : L.compLeftContinuousCompact X (rankOne f) = (L f) • f := by
    ext x
    change L (f x • f) = L f * f x
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [energy, ContinuousLinearMap.comp_apply, h, map_smul, smul_eq_mul, sq]

lemma rankOne_mul (a b : Obs X) : rankOne (a*b) = rankOne a * rankOne b := by
  ext x y
  change a x * b x * (a y * b y) = a x * a y * (b x * b y)
  ring

variable (u : Fin d → Obs X) (L : Obs X →L[ℝ] ℝ)

def moment (f : Obs X) (n : ℕ) := energy L (rankOne f * dot u ^ n)

lemma step (f : Obs X) (n : ℕ) :
    moment u L f (n+1) = (1/4 : ℝ) * ∑ i, moment u L (f * u i) n := by
  unfold moment
  have iden : rankOne f * dot u ^ (n+1) =
      (1/4 : ℝ) • ∑ i, rankOne (f * u i) * dot u ^ n := by
    ext x y
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply, smul_eq_mul, rankOne_mul, pow_succ']
    have h : dot u x y = (1/4 : ℝ) * ∑ i, rankOne (u i) x y := by
      simp only [dot, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h]
    ring
  rw [iden, map_smul, smul_eq_mul, map_sum]

lemma moment_nonneg (n : ℕ) (f : Obs X) : 0 ≤ moment u L f n := by
  induction n generalizing f with
  | zero => simpa only [moment, pow_zero (dot u), mul_one, rankOne_eval] using sq_nonneg (L f)
  | succ n ih =>
    rw [step]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => ih _))

def vanishes (f : Obs X) := ∀ n, moment u L f n = 0

lemma next_vanishes {f : Obs X} (h : vanishes u L f) (i : Fin d) :
    vanishes u L (f * u i) := by
  intro n
  have e := h (n+1)
  rw [step, mul_eq_zero] at e
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => moment_nonneg u L n (f * u j))).mp
    (e.resolve_left (by norm_num)) i (Finset.mem_univ _)

def good (g : Obs X) := ∀ f, vanishes u L f → L (f*g) = 0

lemma dense_step {g : Obs X} (hg : g ∈ Algebra.adjoin ℝ (Set.range u)) :
    ∀ a, good u L a → good u L (g*a) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro a ha f hf
    rw [← mul_assoc]
    exact ha _ (next_vanishes u L hf i)
  | algebraMap r =>
    intro a ha f hf
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, map_smul, ha f hf, smul_zero]
  | add x y _ _ hx hy =>
    intro a ha f hf
    rw [add_mul, mul_add, map_add, hx a ha f hf, hy a ha f hf, add_zero]
  | mul x y _ _ hx hy =>
    intro a ha
    rw [mul_assoc]
    exact hx _ (hy _ ha)

lemma all_zero (sep : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y)
    (h : vanishes u L 1) (g : Obs X) : L g = 0 := by
  let A := Algebra.adjoin ℝ (Set.range u)
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := sep x y hxy
    exact ⟨u i, ⟨u i, Algebra.subset_adjoin (Set.mem_range_self i), rfl⟩, hi⟩
  have h1 : good u L 1 := by
    intro f hf
    have he := hf 0
    rw [moment, pow_zero (dot u), mul_one, rankOne_eval] at he
    rw [mul_one]
    exact sq_eq_zero_iff.mp he
  have hg : g ∈ closure (A : Set (Obs X)) :=
    continuousMap_mem_subalgebra_closure_of_separatesPoints A hs g
  have hc : IsClosed {f : Obs X | L f = 0} := isClosed_eq L.continuous continuous_const
  refine (closure_minimal ?_ hc) hg
  intro f hf
  change L f = 0
  simpa using dense_step u L hf 1 h1 1 h

def kernel := ∑' n : ℕ, dot u ^ n

theorem kernel_unique (small : ‖dot u‖ < 1)
    (sep : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y) (zero : L 1 = 0)
    (c : ℝ) (h : ∀ x, L (kernel u x) = c) (g : Obs X) : L g = 0 := by
  have he : energy L (kernel u) = 0 := by
    have hh : L.compLeftContinuousCompact X (kernel u) = c • (1 : Obs X) := by
      ext x
      change L (kernel u x) = c * 1
      rw [h, mul_one]
    rw [energy, ContinuousLinearMap.comp_apply, hh, map_smul, zero, smul_zero]
  have has : HasSum (fun n => energy L (dot u ^ n)) 0 := by
    rw [← he]
    have hs : Summable (fun n : ℕ => dot u ^ n) :=
      summable_geometric_of_norm_lt_one (x := dot u) small
    have hx := hs.hasSum.map (energy L) (energy L).continuous
    exact hx
  have r : rankOne (1 : Obs X) = 1 := by ext x y; change (1:ℝ)*1 = 1; norm_num
  apply all_zero u L sep _ g
  intro n
  have nn (k : ℕ) : 0 ≤ energy L (dot u ^ k) := by
    simpa only [moment, r, one_mul (dot u ^ k)] using moment_nonneg u L k 1
  rw [moment, r, one_mul (dot u ^ n)]
  exact le_antisymm (le_hasSum has n (fun k _ => nn k)) (nn n)


section Laws
variable [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
variable (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [HasOuterApproxClosed X] in
lemma integrableObs (f : Obs X) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg : Obs X →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ x, f x ∂μ
       map_add' := fun f g => integral_add (integrableObs μ f) (integrableObs μ g)
       map_smul' := fun c f => integral_smul c f } : Obs X →ₗ[ℝ] ℝ)
    1 (by
      intro f
      have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x)
        (Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm x))
      simpa [Measure.real] using h)

omit [HasOuterApproxClosed X] in
lemma avg_one : avg μ 1 = 1 := by
  change (∫ _x : X, (1 : ℝ) ∂μ) = 1
  simp

theorem law_identified (small : ‖dot u‖ < 1)
    (sep : ∀ x y : X, x ≠ y → ∃ i, u i x ≠ u i y)
    (c : ℝ) (h : ∀ x, avg μ (kernel u x) - avg ν (kernel u x) = c) : μ = ν := by
  have z : (avg μ - avg ν) 1 = 0 := by simp [avg_one]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have e := kernel_unique u (avg μ - avg ν) small sep z c h f.toContinuousMap
  exact sub_eq_zero.mp e

end Laws


abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

def axis (i : Fin d) : Obs (Sphere d) :=
  ⟨fun x => x.val i, (EuclideanSpace.proj i).continuous.comp continuous_subtype_val⟩

lemma axes_separate (x y : Sphere d) (h : x ≠ y) : ∃ i, axis i x ≠ axis i y := by
  by_contra! hh
  apply h
  apply Subtype.ext
  ext i
  exact hh i

lemma dot_eval (x y : Sphere d) :
    dot axis x y = (1/4 : ℝ) * inner (𝕜 := ℝ) y.val x.val := by
  simp only [dot, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply congrArg (fun z : ℝ => (1/4 : ℝ) * z)
  apply Finset.sum_congr rfl
  intro i _
  change x.val i * y.val i = x.val i * star (y.val i)
  simp

lemma dot_small (d : ℕ) : ‖dot (@axis d)‖ < 1 := by
  refine lt_of_le_of_lt ?_ (show (1/4:ℝ) < 1 by norm_num)
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1/4)).mpr
  intro x
  apply (ContinuousMap.norm_le _ (by norm_num : (0:ℝ) ≤ 1/4)).mpr
  intro y
  have x1 : ‖x.val‖ = 1 := by simp
  have y1 : ‖y.val‖ = 1 := by simp
  have h := norm_inner_le_norm (𝕜 := ℝ) y.val x.val
  rw [y1,x1,one_mul] at h
  rw [dot_eval, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  exact mul_le_of_le_one_right (by norm_num) h

def reverseDir (x : Sphere d) : Sphere d := ⟨-x.val, by simp [Metric.mem_sphere]⟩

lemma reverse_twice (x : Sphere d) : reverseDir (reverseDir x) = x := by
  apply Subtype.ext
  exact neg_neg _

lemma kernel_formula (x y : Sphere d) :
    kernel axis (reverseDir x) y = (1 + inner (𝕜 := ℝ) y.val x.val / 4)⁻¹ := by
  let K := dot (@axis d)
  have small : ‖K‖ < 1 := dot_small d
  have hs : Summable (fun n : ℕ => K ^ n) :=
    summable_geometric_of_norm_lt_one (x := K) small
  have h1 := hs.hasSum.map (ContinuousMap.evalCLM ℝ (M := C(Sphere d,ℝ)) (reverseDir x))
    (ContinuousMap.evalCLM ℝ (M := C(Sphere d,ℝ)) (reverseDir x)).continuous
  have h2 := h1.map (ContinuousMap.evalCLM ℝ (M := ℝ) y)
    (ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous
  have h3 : HasSum (fun n : ℕ => K (reverseDir x) y ^ n) (kernel axis (reverseDir x) y) := by
    change HasSum (fun n : ℕ => (K ^ n) (reverseDir x) y) (kernel axis (reverseDir x) y) at h2
    simp only [ContinuousMap.pow_apply] at h2
    exact h2
  have sm : ‖K (reverseDir x) y‖ < 1 :=
    lt_of_le_of_lt ((K (reverseDir x)).norm_coe_le_norm y)
      (lt_of_le_of_lt (K.norm_coe_le_norm _) small)
  rw [h3.unique (hasSum_geometric_of_norm_lt_one sm)]
  unfold K
  rw [dot_eval]
  change (1 - 1/4 * inner (𝕜 := ℝ) y.val (-x.val))⁻¹ = _
  rw [inner_neg_right]
  congr 1
  ring

local instance sphereMeas (d : ℕ) : MeasurableSpace (Sphere d) := borel _
local instance sphereBorel (d : ℕ) : BorelSpace (Sphere d) := ⟨rfl⟩

variable (μ ν : Measure (Sphere d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Cost per unit length, evaluated at the direction of travel.
A common baseline ε ≥ 0 does not affect the time differences. -/
def cost (ε : ℝ) (x : Sphere d) :=
  ε + 15/4 * avg μ (kernel axis (reverseDir x)) - 3

def timeGap (ε D : ℝ) (ref x : Sphere d) :=
  D * cost μ ε x - D * cost μ ε ref

theorem probabilityCostGap (ε : ℝ) {D : ℝ} (hD : 0 < D) (ref : Sphere d) :
    (μ = ν ↔ cost μ ε = cost ν ε) ∧
    (cost μ ε = cost ν ε ↔ timeGap μ ε D ref = timeGap ν ε D ref) := by
  have toGap : cost μ ε = cost ν ε → timeGap μ ε D ref = timeGap ν ε D ref := by
    intro h
    funext x
    rw [timeGap, timeGap, h]
  have back : timeGap μ ε D ref = timeGap ν ε D ref → μ = ν := by
    intro he
    apply law_identified axis μ ν (dot_small d) axes_separate
      (avg μ (kernel axis (reverseDir ref)) - avg ν (kernel axis (reverseDir ref)))
    intro x
    have e := congrFun he (reverseDir x)
    rw [timeGap, timeGap, ← mul_sub, ← mul_sub, mul_right_inj' hD.ne'] at e
    simp only [cost, reverse_twice] at e
    linarith
  have forward : μ = ν → cost μ ε = cost ν ε := by
    intro h
    subst ν
    rfl
  exact ⟨⟨forward, back ∘ toGap⟩, ⟨toGap, forward ∘ back⟩⟩

end AllDirections
