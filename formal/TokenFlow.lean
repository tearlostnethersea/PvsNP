import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional token laws as an interval flow

A state can contain the complete token history. A single uniform initial
phase indexes the trajectories. The geometry at a node consists of the
images of the unit interval under increasing or constant affine clocks.
Block and endpoint tests are arbitrary functions of the state.
-/
noncomputable section
open MeasureTheory
namespace TokenFlow
variable {H : Type} {m : ℕ}

structure Law (H : Type) (m : ℕ) where
  p : H → Fin m → ℝ
  nonneg : ∀ h i, 0 ≤ p h i
  total : ∀ h, ∑ i, p h i = 1

variable (P Q : Law H m)

def clock (h : H) (i : Fin m) (t : ℝ) := P.p h i * t

def gap (h : H) (i j : Fin m) (t : ℝ) := clock P h i t - clock P h j t

/-- Pairwise clock differences fix all probabilities by normalization. -/
theorem law_iff_gaps (h : H) {T : ℝ} (hT : 0 < T) (ref : Fin m) :
    P.p h = Q.p h ↔ ∀ i, gap P h i ref T = gap Q h i ref T := by
  constructor
  · intro e i
    rw [gap,gap,clock,clock,clock,clock,e]
  intro g
  have eq (i : Fin m) : P.p h i - Q.p h i = P.p h ref - Q.p h ref := by
    have e := g i
    unfold gap clock at e
    rw [← sub_mul, ← sub_mul, mul_left_inj' hT.ne'] at e
    linarith
  have d := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_sub_distrib, P.total, Q.total, sub_self, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at d
  have pos : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt ref.isLt
  have z := (mul_eq_zero.mp d.symm).resolve_left pos.ne'
  funext i
  exact sub_eq_zero.mp ((eq i).trans z)

def offset (h : H) (i : Fin m) := ∑ j ∈ Finset.Iio i, P.p h j

def start (h : H) (l w : ℝ) (i : Fin m) := l + w * offset P h i

def slot (h : H) (l w : ℝ) (i : Fin m) :=
  Set.Ico (start P h l w i) (start P h l w i + clock P h i w)

lemma offset_sum (h : H) (i : Fin m) :
    offset P h i + P.p h i = ∑ j ∈ insert i (Finset.Iio i), P.p h j := by
  rw [Finset.sum_insert (by simp), add_comm]
  rfl

lemma slot_inside (h : H) (l w : ℝ) (hw : 0 ≤ w) (i : Fin m) :
    slot P h l w i ⊆ Set.Ico l (l+w) := by
  have lo : 0 ≤ offset P h i := Finset.sum_nonneg (fun j _ => P.nonneg h j)
  have hi : offset P h i + P.p h i ≤ 1 := by
    rw [offset_sum, ← P.total h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => P.nonneg h j)
  apply Set.Ico_subset_Ico
  · exact le_add_of_nonneg_right (mul_nonneg hw lo)
  · unfold start clock
    linarith [mul_le_mul_of_nonneg_left hi hw]

lemma slot_before (h : H) (l w : ℝ) (hw : 0 ≤ w) {i j : Fin m} (lt : i < j) :
    Disjoint (slot P h l w i) (slot P h l w j) := by
  have a : offset P h i + P.p h i ≤ offset P h j := by
    rw [offset_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => P.nonneg h k)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | e
    · exact Finset.mem_Iio.mpr lt
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp e) lt)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have x1 := hx.2
  have x2 := hy.1
  unfold start clock at x1
  unfold start at x2
  linarith [mul_le_mul_of_nonneg_left a hw]

lemma slot_disjoint (h : H) (l w : ℝ) (hw : 0 ≤ w) {i j : Fin m} (ne : i ≠ j) :
    Disjoint (slot P h l w i) (slot P h l w j) := by
  rcases lt_or_gt_of_ne ne with a | a
  · exact slot_before P h l w hw a
  · exact (slot_before P h l w hw a).symm

lemma slot_width (h : H) (i : Fin m) (l w : ℝ) (hw : 0 ≤ w) :
    volume.real (slot P h l w i) = clock P h i w := by
  rw [slot, Real.volume_real_Ico, add_sub_cancel_left,
    clock, max_eq_left (mul_nonneg (P.nonneg h i) hw)]


/-- A lower segment in token order covers exactly the initial part of the parent. -/
lemma initial_segment (h : H) (l w : ℝ) (hw : 0 ≤ w) (s : Finset (Fin m))
    (low : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    (⋃ i ∈ (s : Set (Fin m)), slot P h l w i) =
    Set.Ico l (l+w*(∑ j ∈ s, P.p h j)) := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step a s lt ih =>
    have ha : a ∉ s := fun e => (lt a e).false
    have e : s = Finset.Iio a := by
      ext j
      rw [Finset.mem_Iio]
      refine ⟨lt j,fun hj => ?_⟩
      exact (Finset.mem_insert.mp (low a (Finset.mem_insert_self _ _) j hj)).resolve_left hj.ne
    have ls : ∀ i ∈ s, ∀ j, j < i → j ∈ s := by
      intro i hi j hj
      rw [e,Finset.mem_Iio]
      exact hj.trans (lt i hi)
    have sum : ∑ j ∈ s, P.p h j = offset P h a := by rw [e,offset]
    have nn : 0 ≤ offset P h a := Finset.sum_nonneg (fun j _ => P.nonneg h j)
    have ll : l ≤ start P h l w a := le_add_of_nonneg_right (mul_nonneg hw nn)
    have rr : start P h l w a ≤ start P h l w a + clock P h a w :=
      le_add_of_nonneg_right (mul_nonneg (P.nonneg h a) hw)
    rw [Finset.coe_insert, Set.biUnion_insert, ih ls, Finset.sum_insert ha, sum,
      Set.union_comm, slot, show l + w * offset P h a = start P h l w a from rfl,
      Set.Ico_union_Ico_eq_Ico ll rr]
    unfold start clock
    ring_nf

theorem cover (h : H) (l w : ℝ) (hw : 0 ≤ w) :
    (⋃ i, slot P h l w i) = Set.Ico l (l+w) := by
  simpa [P.total] using initial_segment P h l w hw Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)

theorem unique_branch (h : H) (l w x : ℝ) (hw : 0 ≤ w) (hx : x ∈ Set.Ico l (l+w)) :
    ∃! i, x ∈ slot P h l w i := by
  rw [← cover P h l w hw, Set.mem_iUnion] at hx
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra e
  exact Set.disjoint_left.mp (slot_disjoint P h l w hw e) hj hi

theorem zero_slot (h : H) (i : Fin m) (l w : ℝ) (hi : P.p h i = 0) :
    slot P h l w i = ∅ := by simp [slot,clock,hi]

theorem recover (h : H) (i : Fin m) (l w : ℝ) (hw : 0 < w) :
    volume.real (slot P h l w i) / w = P.p h i := by
  rw [slot_width P h i l w hw.le, clock, mul_div_cancel_right₀ _ hw.ne']

variable (step : H → Fin m → H) (allow accept : H → Bool)

/-- Probability of passing allow at times 0,...,n-1 and accept at time n. -/
def mass : ℕ → H → ℝ
  | 0, h => if accept h then 1 else 0
  | n+1, h => if allow h then ∑ i, P.p h i * mass n (step h i) else 0

/-- Set of initial phases satisfying the same tests. Its construction
uses interval geometry and union, without any probability summation. -/
def region : ℕ → H → ℝ → ℝ → Set ℝ
  | 0, h, l, w => if accept h then Set.Ico l (l+w) else ∅
  | n+1, h, l, w => if allow h then
      ⋃ i, region n (step h i) (start P h l w i) (clock P h i w)
    else ∅

lemma region_measurable (n : ℕ) (h : H) (l w : ℝ) :
    MeasurableSet (region P step allow accept n h l w) := by
  induction n generalizing h l w with
  | zero => rw [region]; split <;> simp
  | succ n ih =>
    rw [region]
    split
    · exact MeasurableSet.iUnion (fun i => ih _ _ _)
    · exact MeasurableSet.empty

lemma inside (n : ℕ) (h : H) (l w : ℝ) (hw : 0 ≤ w) :
    region P step allow accept n h l w ⊆ Set.Ico l (l+w) := by
  induction n generalizing h l w with
  | zero => rw [region]; split <;> simp
  | succ n ih =>
    rw [region]
    split
    · apply Set.iUnion_subset
      intro i
      exact Set.Subset.trans (ih _ _ _ (mul_nonneg (P.nonneg h i) hw)) (slot_inside P h l w hw i)
    · exact Set.empty_subset _

/-- Exact, finite-time equality of the probability and geometric laws. -/
theorem mass_equals_length (n : ℕ) (h : H) (l w : ℝ) (hw : 0 ≤ w) :
    volume.real (region P step allow accept n h l w) = w * mass P step allow accept n h := by
  induction n generalizing h l w with
  | zero =>
    rw [region,mass]
    split <;> simp [Real.volume_real_Ico, max_eq_left hw]
  | succ n ih =>
    rw [region,mass]
    split
    · have sub (i : Fin m) :
          region P step allow accept n (step h i) (start P h l w i) (clock P h i w)
            ⊆ slot P h l w i :=
        inside P step allow accept n _ _ _ (mul_nonneg (P.nonneg h i) hw)
      rw [measureReal_iUnion_fintype (fun i j ne =>
        (slot_disjoint P h l w hw ne).mono (sub i) (sub j))
        (fun i => region_measurable P step allow accept n _ _ _)
        (fun i => (measure_lt_top_mono (sub i) measure_Ico_lt_top).ne), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih _ _ (clock P h i w) (mul_nonneg (P.nonneg h i) hw),clock]
      ring
    · simp

theorem at_time (n : ℕ) (h : H) :
    volume.real (region P step (fun _ => true) accept n h 0 1) =
    mass P step (fun _ => true) accept n h := by
  simpa using mass_equals_length P step (fun _ => true) accept n h 0 1 zero_le_one

theorem first_hit (n : ℕ) (h : H) :
    volume.real (region P step (fun s => !(accept s)) accept n h 0 1) =
    mass P step (fun s => !(accept s)) accept n h := by
  simpa using mass_equals_length P step (fun s => !(accept s)) accept n h 0 1 zero_le_one


/-- The union defining region has exactly one possible next token at a
given phase. This is the deterministic step of the geometric flow. -/
theorem phase_step (n : ℕ) (h : H) (l w x : ℝ) (hw : 0 ≤ w) (i : Fin m)
    (hx : x ∈ slot P h l w i) :
    x ∈ region P step allow accept (n+1) h l w ↔ allow h = true ∧
      x ∈ region P step allow accept n (step h i) (start P h l w i) (clock P h i w) := by
  rw [region]
  split
  next ha =>
    rw [Set.mem_iUnion, and_iff_right ha]
    refine ⟨?_, fun ht => ⟨i,ht⟩⟩
    rintro ⟨j,hj⟩
    have hs : x ∈ slot P h l w j :=
      inside P step allow accept n (step h j) (start P h l w j) (clock P h j w)
        (mul_nonneg (P.nonneg h j) hw) hj
    have eq : j = i :=
      (unique_branch P h l w x hw (slot_inside P h l w hw i hx)).unique hs hx
    rwa [eq] at hj
  next ha => simp [ha]

theorem conserved (n : ℕ) (h : H) :
    mass P step (fun _ => true) (fun _ => true) n h = 1 := by
  induction n generalizing h with
  | zero => simp [mass]
  | succ n ih => simp [mass, ih, P.total]

/-- An entire collection of conditional clock differences can be used
in place of the original conditional probabilities, at any finite time. -/
theorem flow_from_gaps {T : ℝ} (hT : 0 < T) (ref : Fin m)
    (e : ∀ h i, gap P h i ref T = gap Q h i ref T)
    (n : ℕ) (h : H) :
    volume.real (region Q step allow accept n h 0 1) = mass P step allow accept n h := by
  have he : P.p = Q.p := funext (fun s => (law_iff_gaps P Q s hT ref).mpr (e s))
  have same : P = Q := by
    cases P
    cases Q
    simp_all
  subst Q
  simpa using mass_equals_length P step allow accept n h 0 1 zero_le_one

end TokenFlow
