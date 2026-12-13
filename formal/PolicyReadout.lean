import ContinuousFlow

/-! A binary output policy with finitely many observable classes.
Within a class true means "deviate from the preferred bit". The next
probability depends on past actions, not their unknown correctness. -/
noncomputable section
namespace PolicyReadout

def weight (a b : ℕ) : ℝ :=
  (a.factorial : ℝ) * b.factorial / (a+b+1).factorial

def next (a b : ℕ) : ℝ := ((a:ℝ)+1)/(a+b+2)

theorem normalized (a b : ℕ) : next a b + next b a = 1 := by
  unfold next
  rw [add_comm (b:ℝ) a, ← add_div]
  exact (div_eq_one_iff_eq (by positivity)).mpr (by ring)

theorem weight_succ (a b : ℕ) : weight a b * next a b = weight (a+1) b := by
  unfold weight next
  rw [show a+1+b+1 = (a+b+1)+1 by omega, Nat.factorial_succ (a+b+1),
    Nat.factorial_succ a]
  push_cast
  rw [show (a:ℝ)+b+1+1 = a+b+2 by ring]
  rw [div_mul_div_comm, mul_comm ((a:ℝ)+b+2)]
  ring

theorem weight_other (a b : ℕ) : weight a b * next b a = weight a (b+1) := by
  have symm (i j : ℕ) : weight i j = weight j i := by
    unfold weight
    rw [Nat.add_comm i j, mul_comm]
  rw [symm a b, weight_succ, symm]

/-- The head is the most recent action. -/
def law : List Bool → ℝ
  | [] => 1
  | x :: xs =>
    let a := xs.count true
    let b := xs.count false
    law xs * (if x then next a b else next b a)

theorem law_eq (xs : List Bool) :
    law xs = weight (xs.count true) (xs.count false) := by
  induction xs with
  | nil => norm_num [law, weight]
  | cons x xs ih =>
    cases x <;> simp [law, ih, weight_succ, weight_other]

theorem shell (a b : ℕ) :
    weight a b * ((a+b).choose a : ℝ) * ((a:ℝ)+b+1) = 1 := by
  rw [Nat.cast_choose ℝ (show a ≤ a+b by omega), Nat.add_sub_cancel_left]
  unfold weight
  rw [Nat.factorial_succ (a+b)]
  push_cast
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero a)
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero b)
  have hc : ((a+b).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (a+b))
  field_simp
  ring

theorem dominance (a b : ℕ) {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) :
    q^a * (1-q)^b ≤ ((a:ℝ)+b+1) * weight a b := by
  let n := a+b
  have e := Finset.single_le_sum (s := Finset.range (n+1))
    (f := fun j => q^j * (1-q)^(n-j) * (n.choose j:ℝ))
    (fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg lo _)
      (pow_nonneg (sub_nonneg.mpr hi) _)) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (show a < n+1 by unfold n; omega))
  dsimp only at e
  rw [← add_pow, show q+(1-q) = 1 by ring, one_pow, show n-a = b by unfold n; omega] at e
  have h : 0 < (n.choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ n by unfold n; omega)
  apply le_of_mul_le_mul_right _ h
  apply e.trans
  unfold n
  exact le_of_eq (by linarith [shell a b])

theorem weight_nonneg (a b : ℕ) : 0 ≤ weight a b := by
  unfold weight
  positivity

/-- After grouping a path by the realized classes, each pair of counts
is bounded by the total generation horizon m. -/
theorem classes {k : ℕ} (a b : Fin k → ℕ) (q : Fin k → ℝ)
    (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1) {m : ℕ} (len : ∀ i, a i + b i ≤ m) :
    (∏ i, q i ^ a i * (1-q i) ^ b i) ≤
    ((m:ℝ)+1)^k * ∏ i, weight (a i) (b i) := by
  have h (i : Fin k) : q i ^ a i * (1-q i) ^ b i ≤
      ((m:ℝ)+1) * weight (a i) (b i) := by
    apply (dominance _ _ (lo i) (hi i)).trans
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
    exact_mod_cast Nat.add_le_add_right (len i) 1
  have e := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (pow_nonneg (lo i) (a i))
      (pow_nonneg (sub_nonneg.mpr (hi i)) (b i))) (fun i _ => h i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using e

/-- Multiply a pointwise bound by an indicator via a finite event sum. -/
theorem event {X : Type} (A : Finset X) (p u : X → ℝ) {c : ℝ}
    (le : ∀ x ∈ A, p x ≤ c * u x) :
    ∑ x ∈ A, p x ≤ c * ∑ x ∈ A, u x := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum le

/-- If every realized transition loses at most an ε fraction, at most
m ε of the path probability is lost. -/
theorem rounding {m : ℕ} (u v : Fin m → ℝ) {ε : ℝ} (hi : ε ≤ 1)
    (lo : ∀ i, 0 ≤ u i) (ratio : ∀ i, (1-ε)*u i ≤ v i) :
    (1-(m:ℝ)*ε) * (∏ i, u i) ≤ ∏ i, v i := by
  have e := one_add_mul_le_pow (a := -ε) (by linarith) m
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at e
  apply le_trans (mul_le_mul_of_nonneg_right e (Finset.prod_nonneg (fun i _ => lo i)))
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (sub_nonneg.mpr hi) (lo i)) (fun i _ => ratio i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using h

theorem next_floor {a b m : ℕ} (h : a+b < m) :
    1 / ((m:ℝ)+1) ≤ next a b := by
  unfold next
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (a:ℝ)+b+1 ≤ m := by exact_mod_cast h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) m)]

/-- Round the deviation probability down. The probability of the
preferred bit is rounded up. Both retain the required multiplicative share. -/
theorem floor_step {a b m : ℕ} (h : a+b < m) {D : ℝ} (size : 2*m*(m+1:ℝ) ≤ D) :
    let q := next a b
    let v := (⌊D*q⌋ : ℝ)/D
    (1-1/(2*m:ℝ))*q ≤ v ∧ (1-1/(2*m:ℝ))*(1-q) ≤ 1-v := by
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have dp : 0 < D := lt_of_lt_of_le (by positivity) size
  have ql := next_floor h
  have qp : 0 ≤ next a b := le_trans (by positivity) ql
  have qu : next a b ≤ 1 := by
    have n : 0 ≤ next b a := by unfold next; positivity
    linarith [normalized a b]
  have m1 : 1 ≤ next a b * (m+1:ℝ) := (div_le_iff₀ (by positivity)).mp ql
  have small : 1 ≤ 1/(2*m:ℝ) * next a b * D := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right size qp, mul_le_mul_of_nonneg_left m1 hm.le]
  dsimp only
  constructor
  · rw [le_div_iff₀ dp]
    linarith [Int.lt_floor_add_one (D * next a b)]
  · have e : (⌊D * next a b⌋ : ℝ) / D ≤ next a b :=
      (div_le_iff₀ dp).mpr (by rw [mul_comm]; exact Int.floor_le _)
    linarith [mul_nonneg (by positivity : 0 ≤ 1/(2*m:ℝ)) (sub_nonneg.mpr qu)]

theorem half_path {m : ℕ} (hm : 0 < m) (u v : Fin m → ℝ)
    (lo : ∀ i, 0 ≤ u i) (ratio : ∀ i, (1-1/(2*m:ℝ))*u i ≤ v i) :
    (∏ i, u i) ≤ 2 * ∏ i, v i := by
  have p : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h := rounding u v (show 1/(2*m:ℝ) ≤ 1 by rw [div_le_iff₀ (by linarith)]; linarith)
    lo ratio
  have mp : (m:ℝ) ≠ 0 := by linarith
  rw [show 1-(m:ℝ)*(1/(2*m:ℝ)) = 1/2 by field_simp; ring] at h
  linarith

/-- Finite event bound given the count factorization of path likelihoods. -/
theorem rounded_event {X : Type} {m k : ℕ} (A : Finset X)
    (a b : X → Fin k → ℕ) (q : Fin k → ℝ) (v : X → ℝ)
    (lo : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1)
    (len : ∀ x ∈ A, ∀ i, a x i + b x i ≤ m)
    (half : ∀ x ∈ A, (∏ i, weight (a x i) (b x i)) ≤ 2 * v x) :
    (∑ x ∈ A, ∏ i, q i ^ a x i * (1-q i)^b x i) ≤
      2 * ((m:ℝ)+1)^k * ∑ x ∈ A, v x := by
  apply event
  intro x hx
  have c := classes (a x) (b x) q lo hi (len x hx)
  have h := mul_le_mul_of_nonneg_left (half x hx) (show 0 ≤ ((m:ℝ)+1)^k by positivity)
  linarith

end PolicyReadout
