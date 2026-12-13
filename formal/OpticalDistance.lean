import AllDirections

/-!
# From a direction law to a directed optical distance
Travel time depends on displacement. A strictly positive common baseline
makes the directed distance nondegenerate even for a point mass.
-/
noncomputable section
open ContinuousMap MeasureTheory
namespace AllDirections
attribute [local instance] sphereMeas sphereBorel
variable {d : ℕ}
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

def k (t : ℝ) := 3*(1-t)/(4+t)
def a (w : ℝ) := 3*(4+2*w-w^2)/(4+w)^2
def b (w : ℝ) := 15/(4+w)^2

lemma a_pos {w : ℝ} (hw : |w| ≤ 1) : 0 < a w := by
  obtain ⟨l,r⟩ := abs_le.mp hw
  exact div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l)])
    (pow_pos (by linarith) 2)

lemma tangent {w t : ℝ} (hw : |w| ≤ 1) (ht : |t| ≤ 1) :
    k t - (a w - b w * t) = 15 * (t-w)^2 / ((4+t)*(4+w)^2) := by
  have hw' : 0 < 4+w := by linarith [(abs_le.mp hw).1]
  have ht' : 0 < 4+t := by linarith [(abs_le.mp ht).1]
  unfold k a b
  field_simp [hw'.ne', ht'.ne']
  ring

lemma minorant {w t : ℝ} (hw : |w| ≤ 1) (ht : |t| ≤ 1) :
    a w - b w * t ≤ k t := by
  rw [← sub_nonneg, tangent hw ht]
  exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by linarith [(abs_le.mp ht).1]) (sq_nonneg _))

def direction (v : V d) (hv : v ≠ 0) : Sphere d :=
  ⟨‖v‖⁻¹ • v, by simp [Metric.mem_sphere, norm_smul, norm_ne_zero_iff.mpr hv]⟩

def response (x : Sphere d) : Obs (Sphere d) :=
  (15/4:ℝ) • kernel axis (reverseDir x) - (3:ℝ) • (1 : Obs (Sphere d))

def ip (u : Sphere d) (v : V d) := inner (𝕜 := ℝ) u.val v

lemma unit_bound (u x : Sphere d) : |ip u x.val| ≤ 1 := by
  simpa [ip, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u.val x.val

lemma response_eval (x u : Sphere d) : response x u = k (ip u x.val) := by
  have h : 0 < 4 + ip u x.val := by linarith [(abs_le.mp (unit_bound u x)).1]
  have g : 0 < 1 + ip u x.val/4 := by linarith
  change 15/4 * kernel axis (reverseDir x) u - 3*1 = _
  rw [kernel_formula]
  change 15/4 * (1 + ip u x.val/4)⁻¹ - 3*1 = _
  unfold k
  field_simp [h.ne', g.ne']
  ring

def ray (v : V d) : Obs (Sphere d) :=
  if hv : v = 0 then 0 else ‖v‖ • response (direction v hv)

lemma ray_zero : ray (0 : V d) = 0 := by simp [ray]

lemma ray_eval (u : Sphere d) (v : V d) (hv : v ≠ 0) :
    ray v u = ‖v‖ * k (ip u (direction v hv).val) := by
  rw [ray, dif_neg hv, ContinuousMap.smul_apply, response_eval, smul_eq_mul]

lemma ray_nonneg (u : Sphere d) (v : V d) : 0 ≤ ray v u := by
  by_cases hv : v = 0
  · simp [hv,ray_zero]
  rw [ray_eval u v hv]
  obtain ⟨l,r⟩ := abs_le.mp (unit_bound u (direction v hv))
  exact mul_nonneg (norm_nonneg _) (div_nonneg (by linarith) (by linarith))

lemma project (u : Sphere d) (v : V d) (hv : v ≠ 0) :
    ‖v‖ * ip u (direction v hv).val = ip u v := by
  unfold ip direction
  rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

lemma ray_lower (u : Sphere d) (v : V d) {w : ℝ} (hw : |w| ≤ 1) :
    a w * ‖v‖ - b w * ip u v ≤ ray v u := by
  by_cases hv : v = 0
  · simp [hv,ray_zero,ip]
  rw [ray_eval u v hv]
  have h := mul_le_mul_of_nonneg_left (minorant hw (unit_bound u (direction v hv))) (norm_nonneg v)
  rw [← project u v hv]
  linarith

lemma ray_triangle (u : Sphere d) (v z : V d) :
    ray (v+z) u ≤ ray v u + ray z u := by
  by_cases hv : v+z = 0
  · rw [hv, ray_zero, ContinuousMap.zero_apply]
    exact add_nonneg (ray_nonneg u v) (ray_nonneg u z)
  let w := ip u (direction (v+z) hv).val
  have hw : |w| ≤ 1 := unit_bound _ _
  have e : k w = a w - b w * w := by
    apply sub_eq_zero.mp
    rw [tangent hw hw]
    simp
  rw [ray_eval u _ hv, show ip u (direction (v+z) hv).val = w from rfl, e]
  have eq : ‖v+z‖ * w = ip u v + ip u z := by
    rw [show ‖v+z‖ * w = ip u (v+z) from project u (v+z) hv]
    exact inner_add_right _ _ _
  have le := mul_le_mul_of_nonneg_left (norm_add_le v z) (a_pos hw).le
  linarith [ray_lower u v hw, ray_lower u z hw, congrArg (fun r => b w * r) eq]


variable (μ ν : Measure (Sphere d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def travel (ε : ℝ) (v : V d) := ε * ‖v‖ + avg μ (ray v)

def distance (ε : ℝ) (x y : V d) := travel μ ε (y-x)

lemma travel_zero (ε : ℝ) : travel μ ε 0 = 0 := by simp [travel,ray_zero]

lemma travel_on_ray (ε : ℝ) (x : Sphere d) {r : ℝ} (hr : 0 ≤ r) :
    travel μ ε (r • x.val) = r * cost μ ε x := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, travel_zero]
  have nr : ‖r • x.val‖ = r := by simp [norm_smul, Real.norm_of_nonneg h.le]
  have ne : r • x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [nr]; exact h.ne')
  have e : direction (r • x.val) ne = x := by
    apply Subtype.ext
    change ‖r • x.val‖⁻¹ • r • x.val = x.val
    rw [nr, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  rw [travel, ray, dif_neg ne, e, nr, response, map_smul, map_sub, map_smul,
    map_smul, avg_one, cost]
  simp only [smul_eq_mul]
  ring

lemma radial (ε : ℝ) (v : V d) (h : v ≠ 0) :
    travel μ ε v = ‖v‖ * cost μ ε (direction v h) := by
  have a := travel_on_ray μ ε (direction v h) (norm_nonneg v)
  have e : ‖v‖ • (direction v h).val = v := by
    change ‖v‖ • ‖v‖⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
  rwa [e] at a

lemma homogeneous (ε : ℝ) (v : V d) {r : ℝ} (hr : 0 ≤ r) :
    travel μ ε (r • v) = r * travel μ ε v := by
  by_cases hv : v = 0
  · simp [hv,travel_zero]
  have a := travel_on_ray μ ε (direction v hv) (mul_nonneg hr (norm_nonneg v))
  have e : (r*‖v‖) • (direction v hv).val = r • v := by
    change (r*‖v‖) • ‖v‖⁻¹ • v = r • v
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
  rw [e, mul_assoc, ← radial μ ε v hv] at a
  exact a

lemma lower_bound (ε : ℝ) (v : V d) : ε * ‖v‖ ≤ travel μ ε v := by
  apply le_add_of_nonneg_right
  exact integral_nonneg (μ := μ) (f := fun u => ray v u) (fun u => ray_nonneg u v)

theorem travel_triangle {ε : ℝ} (h : 0 ≤ ε) (v z : V d) :
    travel μ ε (v+z) ≤ travel μ ε v + travel μ ε z := by
  have i : avg μ (ray (v+z)) ≤ avg μ (ray v + ray z) :=
    integral_mono (integrableObs μ (ray (v+z))) (integrableObs μ (ray v + ray z))
      (fun u => ray_triangle u v z)
  rw [map_add] at i
  unfold travel
  linarith [mul_le_mul_of_nonneg_left (norm_add_le v z) h]

theorem directed_distance {ε : ℝ} (he : 0 < ε) :
    (∀ x : V d, distance μ ε x x = 0) ∧
    (∀ x y : V d, x ≠ y → 0 < distance μ ε x y) ∧
    (∀ x y z : V d, distance μ ε x z ≤ distance μ ε x y + distance μ ε y z) := by
  refine ⟨fun x => by simp [distance,travel_zero], ?_, ?_⟩
  · intro x y h
    exact lt_of_lt_of_le (mul_pos he (norm_sub_pos_iff.mpr (Ne.symm h)))
      (lower_bound μ ε (y-x))
  · intro x y z
    have t := travel_triangle μ he.le (y-x) (z-y)
    rw [show y-x+(z-y) = z-x by abel] at t
    exact t

def arrivalDiff (ε D : ℝ) (ref x : Sphere d) :=
  distance μ ε 0 (D • x.val) - distance μ ε 0 (D • ref.val)

theorem arrival_eq (ε : ℝ) {D : ℝ} (hD : 0 < D) (ref : Sphere d) :
    arrivalDiff μ ε D ref = timeGap μ ε D ref := by
  funext x
  simp only [arrivalDiff,distance,sub_zero,travel_on_ray μ ε _ hD.le,timeGap]

/-- The same baseline, radius and reference direction are used for both laws.
The equivalence even holds at zero baseline, allowing degenerate distances. -/
theorem probabilityDistanceTime (ε : ℝ) {D : ℝ} (hD : 0 < D) (ref : Sphere d) :
    (μ = ν ↔ distance μ ε = distance ν ε) ∧
    (distance μ ε = distance ν ε ↔ arrivalDiff μ ε D ref = arrivalDiff ν ε D ref) := by
  have fwd : μ = ν → distance μ ε = distance ν ε := by
    intro h
    subst ν
    rfl
  have gap : distance μ ε = distance ν ε → arrivalDiff μ ε D ref = arrivalDiff ν ε D ref := by
    intro e
    funext x
    rw [arrivalDiff, arrivalDiff, e]
  have inv : arrivalDiff μ ε D ref = arrivalDiff ν ε D ref → μ = ν := by
    rw [arrival_eq μ ε hD, arrival_eq ν ε hD]
    have t := probabilityCostGap μ ν ε hD ref
    exact t.1.mpr ∘ t.2.mpr
  exact ⟨⟨fwd,inv ∘ gap⟩,⟨gap,fwd ∘ inv⟩⟩

lemma cost_average (ε : ℝ) (x : Sphere d) :
    cost μ ε x = ε + avg μ (response x) := by
  rw [cost,response,map_sub,map_smul,map_smul,avg_one]
  simp only [smul_eq_mul]
  ring

lemma cost_bounds (ε : ℝ) (x : Sphere d) :
    ε ≤ cost μ ε x ∧ cost μ ε x ≤ ε + 2 := by
  have lo : 0 ≤ avg μ (response x) := by
    apply integral_nonneg (μ := μ) (f := fun u => response x u)
    intro u
    change 0 ≤ response x u
    rw [response_eval, k]
    obtain ⟨h1,h2⟩ := abs_le.mp (unit_bound u x)
    exact div_nonneg (by linarith) (by linarith)
  have hi : avg μ (response x) ≤ avg μ ((2:ℝ) • (1 : Obs (Sphere d))) := by
    apply integral_mono (integrableObs μ _) (integrableObs μ _)
    intro u
    change response x u ≤ 2 * 1
    rw [response_eval, k]
    have h1 := (abs_le.mp (unit_bound u x)).1
    apply (div_le_iff₀ (by linarith : 0 < 4 + ip u x.val)).mpr
    linarith
  rw [map_smul, avg_one, smul_eq_mul, mul_one] at hi
  rw [cost_average]
  constructor <;> linarith

/-! Extra clock rule on admissible velocities. The reading is the elapsed
time of a reference clock at rest minus that of the moving clock. -/

def clockDelay (ε s T : ℝ) (x : Sphere d) :=
  T * (1 - Real.sqrt (1 - (s * cost μ ε x)^2))

lemma clock_recovers_cost {ε s T : ℝ} (he : 0 ≤ ε) (hs : 0 < s) (hT : 0 < T)
    (safe : s*(ε+2) < 1) (x : Sphere d) :
    Real.sqrt (1 - (1 - clockDelay μ ε s T x / T)^2) / s = cost μ ε x := by
  obtain ⟨a1,a2⟩ := cost_bounds μ ε x
  have p := mul_nonneg hs.le (he.trans a1)
  have q := lt_of_le_of_lt (mul_le_mul_of_nonneg_left a2 hs.le) safe
  have t : 0 ≤ 1 - (s * cost μ ε x)^2 := by nlinarith
  rw [clockDelay, mul_div_cancel_left₀ _ hT.ne', sub_sub_cancel,
    Real.sq_sqrt t, sub_sub_cancel, Real.sqrt_sq p, mul_div_cancel_left₀ _ hs.ne']

theorem probabilityDistanceClock {ε s T : ℝ} (he : 0 ≤ ε) (hs : 0 < s) (hT : 0 < T)
    (safe : s*(ε+2) < 1) (ref : Sphere d) :
    (μ = ν ↔ distance μ ε = distance ν ε) ∧
    (distance μ ε = distance ν ε ↔ clockDelay μ ε s T = clockDelay ν ε s T) := by
  have m := (probabilityDistanceTime μ ν ε hT ref).1
  have c := (probabilityCostGap μ ν ε hT ref).1
  refine ⟨m, ⟨fun h => ?_, fun h => ?_⟩⟩
  · funext x
    rw [clockDelay,clockDelay,c.mp (m.mpr h)]
  · apply m.mp
    apply c.mpr
    funext x
    rw [← clock_recovers_cost μ he hs hT safe x, h, clock_recovers_cost ν he hs hT safe x]

/-- Binary law on any line in any finite dimension. -/
theorem antipodal_cost (x : Sphere d) (p : ℝ)
    (law : ∀ f : Obs (Sphere d), avg μ f = p*f x + (1-p)*f (reverseDir x)) :
    cost μ 0 x = 2*(1-p) ∧ cost μ 0 (reverseDir x) = 2*p := by
  have same (v : Sphere d) : ip v v.val = 1 := by
    rw [ip, real_inner_self_eq_norm_sq]
    simp
  have opp (v : Sphere d) : ip v (reverseDir v).val = -1 := by
    change inner (𝕜 := ℝ) v.val (-v.val) = -1
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    simp
  have other : ip (reverseDir x) x.val = -1 := by
    have h := opp (reverseDir x)
    rwa [reverse_twice] at h
  simp only [cost_average, law, response_eval, same, opp, other, k]
  constructor <;> ring

end AllDirections
