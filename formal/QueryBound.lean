import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Finite adaptive decision trees. A query at i returns one bit.
Randomness is a finite distribution on trees. Only the empty input and
the singleton inputs are used. No restriction is placed on local computation. -/
noncomputable section
namespace ClusterQuery

inductive Tree (α : Type) where
  | answer (value : Bool)
  | ask (index : α) (branch : Bool → Tree α)

variable {α : Type} [DecidableEq α]

def run (f : α → Bool) : Tree α → Bool
  | .answer b => b
  | .ask i next => run f (next (f i))

/-- The distinct positions visited on the all-false input. -/
def visited : Tree α → Finset α
  | .answer _ => ∅
  | .ask i next => insert i (visited (next false))

def steps : Tree α → ℕ
  | .answer _ => 0
  | .ask _ next => steps (next false) + 1

def mark (i : α) (j : α) : Bool := decide (j = i)

theorem unqueried {i : α} (T : Tree α) (h : i ∉ visited T) :
    run (mark i) T = run (fun _ => false) T := by
  induction T with
  | answer => rfl
  | ask j next ih =>
    simp only [visited, Finset.mem_insert, not_or] at h
    have e : mark i j = false := by simp [mark, Ne.symm h.1]
    rw [run, run, e]
    exact ih false h.2

theorem visited_le_steps (T : Tree α) : (visited T).card ≤ steps T := by
  induction T with
  | answer => simp [visited, steps]
  | ask j next ih =>
    rw [visited, steps]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih false) 1)

variable {R : Type} [Fintype R] (w : R → ℝ) (alg : R → Tree α)

def yes (f : α → Bool) : ℝ := ∑ r, if run f (alg r) then w r else 0

theorem singleton_gap (nn : ∀ r, 0 ≤ w r) (i : α) :
    yes w alg (mark i) - yes w alg (fun _ => false) ≤
      ∑ r, if i ∈ visited (alg r) then w r else 0 := by
  unfold yes
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro r _
  by_cases h : i ∈ visited (alg r)
  · rw [if_pos h]
    split <;> split <;> linarith [nn r]
  · rw [if_neg h, unqueried _ h, sub_self]

/-- Expected number of probes on the empty input, for any acceptance gap.
No normalization is needed when the hypotheses use absolute weighted sums. -/
theorem expected_steps [Fintype α] (nn : ∀ r, 0 ≤ w r) {a b : ℝ}
    (empty : yes w alg (fun _ => false) ≤ a)
    (single : ∀ i, b ≤ yes w alg (mark i)) :
    (Fintype.card α : ℝ) * (b-a) ≤ ∑ r, w r * steps (alg r) := by
  have h (i : α) : b-a ≤ ∑ r, if i ∈ visited (alg r) then w r else 0 :=
    (sub_le_sub (single i) empty).trans (singleton_gap w alg nn i)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at sum
  apply sum.trans
  apply Finset.sum_le_sum
  intro r _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast visited_le_steps (alg r)) (nn r)

theorem third_bound [Fintype α] (nn : ∀ r, 0 ≤ w r)
    (empty : yes w alg (fun _ => false) ≤ 1/3)
    (single : ∀ i, 2/3 ≤ yes w alg (mark i)) :
    (Fintype.card α : ℝ) / 3 ≤ ∑ r, w r * steps (alg r) := by
  linarith [expected_steps w alg nn empty single]

end ClusterQuery
