import OpticalDistance
import TokenFlow

/-! A bridge from a complete local directional observation at every state
to finite-time token events, when the token cells and transitions are fixed. -/
noncomputable section
open MeasureTheory AllDirections
namespace TokenFlow
attribute [local instance] AllDirections.sphereMeas AllDirections.sphereBorel
variable {H : Type} {m d : ℕ}
variable (P Q : Law H m)
variable (step : H → Fin m → H) (allow accept : H → Bool)
variable (μ ν : H → Measure (Sphere d))
variable (cell : H → Fin m → Set (Sphere d))

/-- A local equality of laws on the whole sphere implies equality of the
induced token probabilities. The normalization of these probabilities is
part of P and Q. For applications the cells are a fixed measurable partition. -/
theorem field_to_tokens
    (p : ∀ h i, P.p h i = (μ h).real (cell h i))
    (q : ∀ h i, Q.p h i = (ν h).real (cell h i))
    (laws : ∀ h, μ h = ν h) : P = Q := by
  have eq : P.p = Q.p := by
    funext h i
    rw [p, q, laws h]
  cases P
  cases Q
  simp only at eq
  subst_vars
  rfl

variable [∀ h, IsProbabilityMeasure (μ h)] [∀ h, IsProbabilityMeasure (ν h)]

theorem directional_flow (ε : ℝ) {D : ℝ} (hd : 0 < D) (ref : Sphere d)
    (p : ∀ h i, P.p h i = (μ h).real (cell h i))
    (q : ∀ h i, Q.p h i = (ν h).real (cell h i))
    (obs : ∀ h, arrivalDiff (μ h) ε D ref = arrivalDiff (ν h) ε D ref)
    (n : ℕ) (h : H) :
    volume.real (region Q step allow accept n h 0 1) = mass P step allow accept n h := by
  have laws (s : H) : μ s = ν s := by
    have a := probabilityDistanceTime (μ s) (ν s) ε hd ref
    exact a.1.mpr (a.2.mpr (obs s))
  have eq := field_to_tokens P Q μ ν cell p q laws
  rw [← eq]
  simpa using mass_equals_length P step allow accept n h 0 1 zero_le_one

theorem directional_first_hit {ε s T : ℝ} (he : 0 ≤ ε) (hs : 0 < s) (ht : 0 < T)
    (safe : s*(ε+2) < 1) (ref : Sphere d)
    (p : ∀ h i, P.p h i = (μ h).real (cell h i))
    (q : ∀ h i, Q.p h i = (ν h).real (cell h i))
    (obs : ∀ h, clockDelay (μ h) ε s T = clockDelay (ν h) ε s T)
    (n : ℕ) (h : H) :
    volume.real (region Q step (fun a => !(accept a)) accept n h 0 1) =
    mass P step (fun a => !(accept a)) accept n h := by
  have laws (a : H) : μ a = ν a := by
    have c := probabilityDistanceClock (μ a) (ν a) he hs ht safe ref
    exact c.1.mpr (c.2.mpr (obs a))
  have eq := field_to_tokens P Q μ ν cell p q laws
  rw [← eq]
  exact first_hit P step accept n h

end TokenFlow
