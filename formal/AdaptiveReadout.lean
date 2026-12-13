import PolicyReadout

/-! The head of a history is the latest emitted bit. A prediction is a
deterministic function of the actual earlier history. Class labels and
preferences may change after every bit. -/
noncomputable section
namespace PolicyReadout.Adaptive

variable {k : ℕ}
abbrev Predictor (k : ℕ) := List Bool → Bool × Fin k
variable (g : Predictor k)

def flip (s : List Bool) (y : Bool) := y != (g s).1

def count (i : Fin k) (e : Bool) : List Bool → ℕ
  | [] => 0
  | y :: s => count i e s + if i = (g s).2 ∧ flip g s y = e then 1 else 0

theorem count_bound (i : Fin k) (s : List Bool) :
    count g i true s + count g i false s ≤ s.length := by
  induction s with
  | nil => simp [count]
  | cons y s ih =>
    simp only [count, List.length_cons]
    cases flip g s y <;> by_cases e : i = (g s).2 <;> simp [e] at ih ⊢ <;> omega

def path (p : List Bool → ℝ) : List Bool → ℝ
  | [] => 1
  | y :: s => path p s * (if flip g s y then p s else 1 - p s)

def ideal (s : List Bool) :=
  next (count g (g s).2 true s) (count g (g s).2 false s)

def finite (D : ℝ) (s : List Bool) := (⌊D * ideal g s⌋ : ℝ) / D

/-- Accumulate step probabilities by their realized class. -/
theorem group_path (p : List Bool → ℝ) (w : Fin k → ℕ → ℕ → ℝ)
    (init : ∀ i, w i 0 0 = 1)
    (update : ∀ s y, let i := (g s).2
      w i (count g i true (y::s)) (count g i false (y::s)) =
        w i (count g i true s) (count g i false s) * (if flip g s y then p s else 1-p s))
    (s : List Bool) :
    path g p s = ∏ i, w i (count g i true s) (count g i false s) := by
  induction s with
  | nil => simp [path, count, init]
  | cons y s ih =>
    rw [path, ih, Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ (g s).2),
      Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ (g s).2)
        (fun i => w i (count g i true (y::s)) (count g i false (y::s)))]
    have h := update s y
    dsimp only at h
    rw [h, mul_right_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have e := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_singleton] at e
    simp [count, e]

theorem ideal_path (s : List Bool) :
    path g (ideal g) s = ∏ i, weight (count g i true s) (count g i false s) := by
  apply group_path g (ideal g) (fun _ => weight) (by intro i; norm_num [weight])
  intro t y
  dsimp only [ideal]
  cases e : flip g t y
  · simp [count, e, ← weight_other]
    rw [show ∀ a b, 1 - next a b = next b a from fun a b => by linarith [normalized a b]]
    exact Or.inl rfl
  · simp [count, e, weight_succ]

theorem table_path (q : Fin k → ℝ) (s : List Bool) :
    path g (fun t => q (g t).2) s =
      ∏ i, q i ^ count g i true s * (1-q i) ^ count g i false s := by
  apply group_path g _ (fun i a b => q i ^ a * (1-q i) ^ b) (by simp)
  intro t y
  cases e : flip g t y <;> simp [count, e, pow_succ] <;> ring

theorem ideal_unit (s : List Bool) : 0 ≤ ideal g s ∧ ideal g s ≤ 1 := by
  let a := count g (g s).2 true s
  let b := count g (g s).2 false s
  have h : 0 ≤ next b a := by unfold next; positivity
  exact ⟨by unfold ideal next; positivity, by unfold ideal; linarith [normalized a b]⟩

theorem path_nonneg (s : List Bool) : 0 ≤ path g (ideal g) s := by
  rw [ideal_path]
  exact Finset.prod_nonneg (fun _ _ => weight_nonneg _ _)

theorem rounded_path {m : ℕ} (hm : 0 < m) {D : ℝ} (size : 2*m*(m+1:ℝ) ≤ D)
    (s : List Bool) (len : s.length ≤ m) :
    (1 - 1/(2*m:ℝ))^s.length * path g (ideal g) s ≤ path g (finite g D) s := by
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ep : (0:ℝ) ≤ 1-1/(2*m:ℝ) := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]
    linarith
  induction s with
  | nil => simp [path]
  | cons y s ih =>
    rw [List.length_cons] at len
    have h := floor_step (lt_of_le_of_lt (count_bound g (g s).2 s) len) size
    have r : (1-1/(2*m:ℝ)) * (if flip g s y then ideal g s else 1-ideal g s) ≤
        (if flip g s y then finite g D s else 1-finite g D s) := by
      split
      · exact h.1
      · exact h.2
    have p : 0 ≤ (if flip g s y then ideal g s else 1-ideal g s) := by
      split
      · exact (ideal_unit g s).1
      · exact sub_nonneg.mpr (ideal_unit g s).2
    have z := ih (by omega)
    rw [List.length_cons, pow_succ, path, path, mul_mul_mul_comm]
    exact mul_le_mul z r (mul_nonneg ep p)
      ((mul_nonneg (pow_nonneg ep _) (path_nonneg g s)).trans z)

theorem half_history {m : ℕ} (hm : 0 < m) {D : ℝ} (size : 2*m*(m+1:ℝ) ≤ D)
    (s : List Bool) (len : s.length = m) :
    path g (ideal g) s ≤ 2 * path g (finite g D) s := by
  have z := rounded_path g hm size s len.le
  rw [len] at z
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (a := -(1/(2*m:ℝ))) (by
    have e : 1/(2*m:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith) m
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
  have mn : (m:ℝ) ≠ 0 := by linarith
  rw [show 1-(m:ℝ)*(1/(2*m:ℝ)) = 1/2 by field_simp; ring] at h
  linarith [mul_le_mul_of_nonneg_right h (path_nonneg g s)]

/-- Main theorem, starting with the predictor and the success event.
No class factorization, path ratio or assumed bound on counts is needed. -/
theorem adaptive_event {m : ℕ} (hm : 0 < m) {D : ℝ} (size : 2*m*(m+1:ℝ) ≤ D)
    (A : Finset (List Bool)) (len : ∀ s ∈ A, s.length = m)
    (q : Fin k → ℝ) (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1) :
    (∑ s ∈ A, path g (fun t => q (g t).2) s) ≤
      2 * ((m:ℝ)+1)^k * ∑ s ∈ A, path g (finite g D) s := by
  simp_rw [table_path]
  refine rounded_event A (fun s i => count g i true s) (fun s i => count g i false s)
    q (path g (finite g D)) lo hi (fun s hs i => (count_bound g i s).trans_eq (len s hs)) ?_
  intro s hs
  rw [← ideal_path]
  exact half_history g hm size s (len s hs)

end PolicyReadout.Adaptive
