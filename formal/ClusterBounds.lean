import ClusterFormation

/-! Keep the original indices, including the last-to-first edge. A target
omitted from D gives a low point, even when the target crosses the cut
in the lifted interval between two selected peaks. -/
noncomputable section
open Set MeasureTheory
namespace ClusterFormation

variable {k : ℕ} (L : Layout k) (F : Circle → ℝ) (t : ℝ)

def nextIndex (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def edges (D : Finset (Fin k)) := D.filter (fun i => nextIndex i ∈ D)

def targetMass (i : Fin k) := ∫ x in L.a i..L.b i, F x

def aboveMean : Finset (Fin k) :=
  Finset.univ.filter (fun i => t * (L.b i - L.a i) < targetMass L F i)

/-- If an edge cannot be used, the gap or the next target supplies a low
point before the requested later target, measured in one positive turn. -/
theorem low_after (D : Finset (Fin k))
    (cold : ∀ i ∉ D, ∃ x ∈ Icc (L.a i) (L.b i), F x ≤ t)
    {i j : Fin k} (hi : i ∈ D) (hj : j ∈ D)
    (stop : i ∉ edges D ∨ i ∈ blocked L (fun x => F x) t) :
    ∃ x : ℝ, L.b i ≤ x ∧ x ≤ L.a j + (if i < j then 0 else 1) ∧ F x ≤ t := by
  rcases stop with skip | h
  · have out : nextIndex i ∉ D := fun e => skip (Finset.mem_filter.mpr ⟨hi, e⟩)
    have diff : nextIndex i ≠ j := fun e => out (e.symm ▸ hj)
    obtain ⟨x, hx, fx⟩ := cold _ out
    by_cases hc : i.val + 1 < k
    · have v : (nextIndex i).val = i.val + 1 := by simp [nextIndex, hc]
      have left := (L.gap i).le.trans ((L.order i (nextIndex i) (by omega)).trans hx.1)
      refine ⟨x, left, ?_, fx⟩
      split
      · rw [add_zero]
        exact hx.2.trans ((L.gap _).le.trans (L.order _ j (by omega)))
      · have h1 := hx.2.trans ((L.gap _).le.trans (L.end_le _))
        linarith [L.zero_le j]
    · have v : (nextIndex i).val = 0 := by simp [nextIndex, hc]
      have xmax := hx.2.trans ((L.gap _).le.trans (L.order _ j (by omega)))
      refine ⟨x+1, ?_, ?_, ?_⟩
      · linarith [L.gap i, L.end_le i, L.zero_le (nextIndex i), hx.1]
      · rw [if_neg (show ¬i < j by omega)]
        exact add_le_add_right xmax 1
      · rw [AddCircle.coe_add_period]
        exact fx
  · obtain ⟨x, hx, fx⟩ := (blocked_iff L _ t i).mp h
    refine ⟨x, hx.1, ?_, fx⟩
    split
    · next ij => simpa using hx.2.trans (L.order i j ij)
    · linarith [hx.2, L.end_le i, L.zero_le j]

/-- One representative for each marked target whose outgoing edge is cut.
No rotation or assumption that target 0 survives is required. -/
theorem retained_components (D U : Finset (Fin k))
    (hot : ∀ i ∈ D, ∃ x ∈ Icc (L.a i) (L.b i), t < F x)
    (cold : ∀ i ∉ D, ∃ x ∈ Icc (L.a i) (L.b i), F x ≤ t)
    (stop : ∀ i ∈ edges D, i ∉ U → i ∈ blocked L (fun x => F x) t) :
    ((D.card - U.card : ℕ) : ℕ∞) ≤ (hitComponents L t F).encard := by
  classical
  have ex (i : Fin k) : ∃ x : ℝ, i ∈ D → x ∈ Icc (L.a i) (L.b i) ∧ t < F x := by
    by_cases hi : i ∈ D
    · obtain ⟨x,hx⟩ := hot i hi
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose p hp using ex
  let g (i : Fin k) := connectedComponentIn (highSet F t) (p i : Circle)
  let I := D \ U
  have cut (i) (hi : i ∈ I) : i ∉ edges D ∨ i ∈ blocked L (fun x => F x) t :=
    or_iff_not_imp_left.mpr (fun h => stop i (not_not.mp h) (Finset.mem_sdiff.mp hi).2)
  have sep (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ij : i < j) : g i ≠ g j := by
    have di := (Finset.mem_sdiff.mp hi).1
    have dj := (Finset.mem_sdiff.mp hj).1
    obtain ⟨pi, fi⟩ := hp i di
    obtain ⟨pj, fj⟩ := hp j dj
    obtain ⟨x, lx, rx, fx⟩ := low_after L F t D cold di dj (cut i hi)
    obtain ⟨y, ly, ry, fy⟩ := low_after L F t D cold dj di (cut j hj)
    rw [if_pos ij, add_zero] at rx
    rw [if_neg (not_lt.mpr ij.le)] at ry
    have px := lt_of_le_of_ne (pi.2.trans lx)
      (fun e => (not_lt.mpr fx) (e ▸ fi : t < F x))
    have xq := lt_of_le_of_ne (rx.trans pj.1)
      (fun e => (not_lt.mpr fx) (e.symm ▸ fj : t < F x))
    have qy := lt_of_le_of_ne (pj.2.trans ly)
      (fun e => (not_lt.mpr fy) (e ▸ fj : t < F y))
    exact split_lift ((L.zero_le i).trans pi.1) px xq
      (pj.2.trans_lt ((L.gap j).trans_le (L.end_le j))) qy
      (ry.trans (by linarith [pi.1])) fx fy fi fj
  have inj : InjOn g (I : Set (Fin k)) := by
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (fun h => sep j hj i hi h eq.symm))
      (le_of_not_gt (fun h => sep i hi j hj h eq))
  have sub : g '' (I : Set (Fin k)) ⊆ hitComponents L t F := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨pi, fi⟩ := hp i (Finset.mem_sdiff.mp hi).1
    exact ⟨i, p i, pi, fi, rfl⟩
  have h := encard_le_encard sub
  rw [inj.encard_image, encard_coe_eq_coe_finsetCard] at h
  have bound : D.card - U.card ≤ I.card := by
    have e := Finset.card_sdiff_add_card_inter D U
    have m := Finset.card_le_card (Finset.inter_subset_right (s₁ := D) (s₂ := U))
    unfold I
    omega
  exact le_trans (by exact_mod_cast bound : ((D.card - U.card : ℕ) : ℕ∞) ≤ I.card) h

/-- Sort original gap indices by length, without identifying equal lengths. -/
def byLength (E : Finset (Fin k)) :=
  E.toList.mergeSort (fun i j => decide (length L i ≤ length L j))

def shortest (E : Finset (Fin k)) (n : ℕ) :=
  ((byLength L E).take n).toFinset

theorem shortest_spec (E : Finset (Fin k)) {n : ℕ} (hn : n ≤ E.card) :
    shortest L E n ⊆ E ∧ (shortest L E n).card = n ∧
    ∀ i ∈ shortest L E n, ∀ j ∈ E, j ∉ shortest L E n → length L i ≤ length L j := by
  let l := byLength L E
  have perm : l.Perm E.toList := List.mergeSort_perm _ _
  have nodup := perm.nodup_iff.mpr E.nodup_toList
  have nd : (l.take n).Nodup := (List.take_sublist n l).nodup nodup
  have sort : l.Pairwise (fun i j => length L i ≤ length L j) := by
    have h := List.sorted_mergeSort (le := fun i j => decide (length L i ≤ length L j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) E.toList
    simpa only [decide_eq_true_eq] using h
  change (l.take n).toFinset ⊆ E ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hi)))
  · rw [shortest, List.toFinset_card_of_nodup nd, List.length_take, perm.length_eq,
        Finset.length_toList, min_eq_left hn]
  · intro i hi j hj hj'
    have mem : j ∈ l.take n ++ l.drop n := by
      rw [List.take_append_drop]
      exact perm.mem_iff.mpr (Finset.mem_toList.mpr hj)
    have lt := (List.pairwise_append.mp
      (show (l.take n ++ l.drop n).Pairwise (fun a b => length L a ≤ length L b) by
        rwa [List.take_append_drop])).2.2
    exact lt i (List.mem_toFinset.mp hi) j ((List.mem_append.mp mem).resolve_left
      (fun e => hj' (List.mem_toFinset.mpr e)))

theorem shortest_minimal {E J : Finset (Fin k)} (sub : J ⊆ E) :
    ∑ i ∈ shortest L E J.card, length L i ≤ ∑ i ∈ J, length L i := by
  let A := shortest L E J.card
  obtain ⟨_, size, order⟩ := shortest_spec L E (Finset.card_le_card sub)
  have card : (A \ J).card = (J \ A).card := by
    have a := Finset.card_sdiff_add_card_inter A J
    have b := Finset.card_sdiff_add_card_inter J A
    rw [Finset.inter_comm J A] at b
    change A.card = J.card at size
    omega
  change ∑ i ∈ A, length L i ≤ _
  rw [← Finset.sum_inter_add_sum_diff A J, ← Finset.sum_inter_add_sum_diff J A,
    Finset.inter_comm J A]
  apply add_le_add_left
  by_cases h : (J \ A).Nonempty
  · obtain ⟨j,hj,m⟩ := Finset.exists_min_image _ (length L) h
    have b := Finset.mem_sdiff.mp hj
    have a := Finset.sum_le_card_nsmul (A \ J) (length L) (length L j)
      (fun i hi => order i (Finset.mem_sdiff.mp hi).1 j (sub b.1) b.2)
    rw [card] at a
    exact a.trans (Finset.card_nsmul_le_sum _ _ _ m)
  · have a := Finset.not_nonempty_iff_eq_empty.mp h
    rw [a, Finset.card_empty] at card
    rw [a, Finset.card_eq_zero.mp card]

/-- The maximum feasible cardinality, now evaluated on sorted partial sums.
The supremum of the empty family is 0, including when r = 0. -/
def sortedCount (E : Finset (Fin k)) (r : ℕ) (B : ℝ) : ℕ :=
  ((Finset.range r).filter (fun n => n ≤ E.card ∧
    t * ∑ i ∈ shortest L E n, length L i < B)).sup id

theorem sorted_eq_subsets (E : Finset (Fin k)) (r : ℕ) (B : ℝ) (ht : 0 ≤ t) :
    sortedCount L t E r B =
      (E.powerset.filter (fun J => J.card < r ∧ t * ∑ i ∈ J, length L i < B)).sup
        Finset.card := by
  unfold sortedCount
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    obtain ⟨hr, he, cost⟩ := Finset.mem_filter.mp hn
    obtain ⟨sub, size, _⟩ := shortest_spec L E he
    exact le_trans size.ge (Finset.le_sup (f := Finset.card) (b := shortest L E n)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, size.trans_lt
        (Finset.mem_range.mp hr), cost⟩))
  · apply Finset.sup_le
    intro J hJ
    obtain ⟨mem, size, cost⟩ := Finset.mem_filter.mp hJ
    have sub := Finset.mem_powerset.mp mem
    have low := (mul_le_mul_of_nonneg_left (shortest_minimal L sub) ht).trans_lt cost
    exact Finset.le_sup (f := id) (b := J.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr size, Finset.card_le_card sub, low⟩)

theorem sorted_eq_affordable (E : Finset (Fin k)) (B : ℝ) (ht : 0 ≤ t) :
    sortedCount L t E k B = affordable L t E B :=
  sorted_eq_subsets L t E k B ht

theorem one_hit {D : Finset (Fin k)} (ne : D.Nonempty)
    (hot : ∀ i ∈ D, ∃ x ∈ Icc (L.a i) (L.b i), t < F x) :
    1 ≤ (hitComponents L t F).encard := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨x, hx, fx⟩ := hot i hi
  exact one_le_encard_iff_nonempty.mpr ⟨_, i, x, hx, fx, rfl⟩

/-- Theorem 2, lower bound on the original layout, for every threshold.
Input integrals select D. No reindexing, low-point hypotheses or sorted
cost hypotheses are required from the caller. -/
theorem original_circle_bound (cf : Continuous F) (nn : ∀ z, 0 ≤ F z) (ht : 0 < t)
    {B : ℝ} (budget : ∑ i, outside L (fun x => F x) i ≤ B) :
    let D := aboveMean L F t
    ((D.card - sortedCount L t (edges D) D.card B : ℕ) : ℕ∞) ≤
      (hitComponents L t F).encard := by
  classical
  intro D
  let f : ℝ → ℝ := fun x => F x
  have c : Continuous f := cf.comp (AddCircle.continuous_mk' 1)
  have hot : ∀ i ∈ D, ∃ x ∈ Icc (L.a i) (L.b i), t < F x :=
    fun i hi => peak (L.target i).le c (Finset.mem_filter.mp hi).2
  have cold : ∀ i ∉ D, ∃ x ∈ Icc (L.a i) (L.b i), F x ≤ t := by
    intro i hi
    apply low_point (L.target i) c
    exact le_of_not_gt (fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩))
  let U := edges D \ blocked L f t
  let d := sortedCount L t (edges D) D.card B
  by_cases h : D.card ≤ d
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact bot_le
  by_cases one : D.card ≤ d + 1
  · have e : D.card - d = 1 := by omega
    rw [e, Nat.cast_one]
    exact one_hit L F t (Finset.card_pos.mp (by omega : 0 < D.card)) hot
  have stop (i) (hi : i ∈ edges D) (out : i ∉ U) : i ∈ blocked L f t :=
    Classical.byContradiction (fun e => out (Finset.mem_sdiff.mpr ⟨hi,e⟩))
  have size : U.card ≤ d := by
    by_contra! small
    obtain ⟨J, sub, card⟩ := Finset.exists_subset_card_eq (s := U) (show d+1 ≤ U.card by omega)
    have cost := bridge_budget L f t c (fun _ => nn _) budget
      (Finset.card_pos.mp (show 0 < J.card by omega))
      (fun _ hi => (Finset.mem_sdiff.mp (sub hi)).2)
    have incl : J ⊆ edges D := sub.trans Finset.sdiff_subset
    have e : J.card ≤ d := by
      unfold d
      rw [sorted_eq_subsets L t _ _ _ ht.le]
      exact Finset.le_sup (f := Finset.card) (b := J)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr incl, by omega, cost⟩)
    omega
  apply le_trans _ (retained_components L F t D U hot cold stop)
  exact_mod_cast Nat.sub_le_sub_left size D.card

/-! A zero-mass cell adjoining a target can make the equality case strict. -/

theorem zero_on_cell {f : ℝ → ℝ} (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    {a b : ℝ} (ab : a < b) (mass : (∫ u in a..b, f u) = 0)
    {x : ℝ} (hx : x ∈ Icc a b) : f x = 0 := by
  refine le_antisymm (le_of_not_gt (fun h => ?_)) (nn x)
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) ab continuousOn_const cf.continuousOn
    (fun y _ => nn y) ⟨x, hx, h⟩
  simp [mass] at e

theorem peak_at_mean {f : ℝ → ℝ} (cf : Continuous f) {a b : ℝ} (ab : a < b)
    (mass : t * (b-a) = ∫ u in a..b, f u)
    {x : ℝ} (hx : x ∈ Icc a b) (low : f x < t) : ∃ y ∈ Icc a b, t < f y := by
  by_contra! h
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => t) ab cf.continuousOn continuousOn_const
    (fun y hy => h y ⟨hy.1.le, hy.2⟩) ⟨x, hx, low⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, mass] at e
  exact lt_irrefl _ e

/-- Z records targets with a zero-mass neighbour. The neighbour may end
at 1 while the target begins at 0. -/
def forced (Z : Finset (Fin k)) :=
  aboveMean L F t ∪ Z.filter (fun i => t * (L.b i - L.a i) = targetMass L F i)

theorem forced_peak (cf : Continuous F) (nn : ∀ z, 0 ≤ F z) (ht : 0 < t)
    (Z : Finset (Fin k))
    (zeros : ∀ i ∈ Z, ∃ a b x y : ℝ, a < b ∧ (∫ u in a..b, F u) = 0 ∧
      x ∈ Icc a b ∧ y ∈ Icc (L.a i) (L.b i) ∧ (x : Circle) = (y : Circle))
    (i : Fin k) (hi : i ∈ forced L F t Z) :
    ∃ y ∈ Icc (L.a i) (L.b i), t < F y := by
  have c : Continuous (fun x : ℝ => F x) := cf.comp (AddCircle.continuous_mk' 1)
  rcases Finset.mem_union.mp hi with h | h
  · exact peak (L.target i).le c (Finset.mem_filter.mp h).2
  obtain ⟨hz, eq⟩ := Finset.mem_filter.mp h
  obtain ⟨a,b,x,y,ab,m,hx,hy,e⟩ := zeros i hz
  have z : F x = 0 := zero_on_cell c (fun _ => nn _) ab m hx
  rw [e] at z
  exact peak_at_mean t c (L.target i) eq hy (z.trans_lt ht)

/-- U lists usable edges. For each remaining edge between forced targets,
one intervening cell of mean at most t suffices. -/
theorem fixed_cells_bound (cf : Continuous F) (nn : ∀ z, 0 ≤ F z) (ht : 0 < t)
    (Z U : Finset (Fin k))
    (zeros : ∀ i ∈ Z, ∃ a b x y : ℝ, a < b ∧ (∫ u in a..b, F u) = 0 ∧
      x ∈ Icc a b ∧ y ∈ Icc (L.a i) (L.b i) ∧ (x : Circle) = (y : Circle))
    (cuts : ∀ i ∈ edges (forced L F t Z), i ∉ U → ∃ a b : ℝ,
      a < b ∧ L.b i ≤ a ∧ b ≤ L.c i ∧ (∫ x in a..b, F x) ≤ t * (b-a)) :
    let D := forced L F t Z
    ((max (min 1 D.card) (D.card - U.card) : ℕ) : ℕ∞) ≤
      (hitComponents L t F).encard := by
  intro D
  have hot := forced_peak L F t cf nn ht Z zeros
  have c : Continuous (fun x : ℝ => F x) := cf.comp (AddCircle.continuous_mk' 1)
  have cold : ∀ i ∉ D, ∃ x ∈ Icc (L.a i) (L.b i), F x ≤ t := by
    intro i hi
    apply low_point (L.target i) c
    exact le_of_not_gt (fun e => hi (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩)))
  have mono : Monotone (fun n : ℕ => (n : ℕ∞)) := by
    intro a b h
    change (a : ℕ∞) ≤ (b : ℕ∞)
    exact_mod_cast h
  rw [mono.map_max]
  apply max_le
  · by_cases h : D.Nonempty
    · rw [min_eq_left (Finset.card_pos.mpr h), Nat.cast_one]
      exact one_hit L F t h hot
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  · apply retained_components L F t D U hot cold
    intro i hi out
    obtain ⟨a,b,ab,left,right,m⟩ := cuts i hi out
    exact blocked_of_cold L _ t c ab left right m

/-- For N assignments and m satisfying assignments, let the numbers
of gaps of lengths 1, 3 and 5 be 3m, 16N-6m and 3m, respectively.
The strict grid budget is 24N. This lemma verifies the integer optimization,
not the construction of the circuit or the gap multiplicities. -/
def feasiblePick (N m a b c : ℕ) : Prop :=
  a ≤ 3*m ∧ b ≤ 16*N - 6*m ∧ c ≤ 3*m ∧ a + 3*b + 5*c < 24*N ∧ a+b+c < 16*N

theorem circuit_optimum {N m : ℕ} (pos : 0 < N) (le : m ≤ N) :
    (∃ a b c, feasiblePick N m a b c ∧ a+b+c = 8*N - 1 + 2*m) ∧
    (∀ a b c, feasiblePick N m a b c → a+b+c ≤ 8*N - 1 + 2*m) := by
  constructor
  · refine ⟨3*m, 8*N-1-m, 0, ?_⟩
    unfold feasiblePick
    omega
  · intro a b c h
    unfold feasiblePick at h
    omega

theorem decode_counts {N m : ℕ} (pos : 0 < N) (le : m ≤ N) :
    let pooled := 16*N - (8*N - 1 + 2*m)
    let fixed := max 1 (16*N - 3*m)
    (8*N + 1 - pooled) / 2 = m ∧ (16*N - fixed) / 3 = m ∧
    (fixed = 16*N ↔ m = 0) ∧ (pooled = 8*N + 1 ↔ m = 0) := by
  dsimp
  omega

/-- One permanent cut plus one per satisfying assignment.
This leaves one component exactly in the unsatisfiable case. -/
theorem fixed_target_gap {N m : ℕ} (pos : 0 < N) (le : m ≤ N) :
    let hits := max 1 (2*N - (2*N - (1 + m)))
    hits = 1 + m ∧ (hits = 1 ↔ m = 0) ∧ (2 ≤ hits ↔ 0 < m) := by
  dsimp
  omega

theorem relative_test {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (acc : |a - n| < (n : ℝ) / 3) : a < 4/3 ↔ n = 1 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp acc
  constructor
  · intro small
    by_contra ne
    have two : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  · intro eq
    rw [eq, Nat.cast_one] at hi
    linarith

end ClusterFormation
