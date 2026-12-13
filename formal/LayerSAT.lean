import AdaptiveReadout

/-! A certificate for CNF search with a fixed variable order. A core
clause is represented by the ones and zeros required to falsify it, in
coordinates recording deviations from a fixed preferred prefix. -/
noncomputable section
open Finset PolicyReadout PolicyReadout.Adaptive
namespace LayerSAT

variable {f : ℕ}
structure Pattern (f : ℕ) where
  ones : Finset (Fin f)
  zeros : Finset (Fin f)
  deriving DecidableEq

def layer (f j : ℕ) := (univ : Finset (Fin f)).powersetCard j

def bad (j : ℕ) (c : Pattern f) :=
  (layer f j).filter (fun s => c.ones ⊆ s ∧ Disjoint s c.zeros)

def charge (j : ℕ) (c : Pattern f) :=
  if c.ones.card ≤ j then (f - (c.ones ∪ c.zeros).card).choose (j - c.ones.card) else 0

def good (j : ℕ) (C : Finset (Pattern f)) := layer f j \ C.biUnion (bad j)

theorem bad_le (j : ℕ) (c : Pattern f) : (bad j c).card ≤ charge j c := by
  unfold charge
  split
  · let pool := (univ : Finset (Fin f)) \ (c.ones ∪ c.zeros)
    have sz : pool.card = f - (c.ones ∪ c.zeros).card := by
      simp [pool, card_sdiff (subset_univ _)]
    rw [← sz, ← card_powersetCard]
    apply card_le_card_of_injOn (fun s => s \ c.ones)
    · intro s hs
      obtain ⟨m, incl, dis⟩ := mem_filter.mp hs
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨si,no⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨mem_univ _, fun e => (mem_union.mp e).elim no
          (fun z => disjoint_left.mp dis si z)⟩
      · rw [card_sdiff incl, (mem_powersetCard.mp m).2]
    · intro s hs t ht e
      dsimp only at e
      have sub (a) (h : a ∈ bad j c) := (mem_filter.mp h).2.1
      calc s = s \ c.ones ∪ c.ones := (sdiff_union_of_subset (sub s hs)).symm
           _ = t \ c.ones ∪ c.ones := by rw [e]
           _ = t := sdiff_union_of_subset (sub t ht)
  · next h =>
    apply le_of_eq
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    have m := mem_filter.mp hs
    exact h ((card_le_card m.2.1).trans_eq (mem_powersetCard.mp m.1).2)

theorem layer_bound (j : ℕ) (C : Finset (Pattern f)) :
    f.choose j - ∑ c ∈ C, charge j c ≤ (good j C).card := by
  have e : (C.biUnion (bad j)).card ≤ ∑ c ∈ C, charge j c :=
    card_biUnion_le.trans (sum_le_sum (fun c _ => bad_le j c))
  have size : (layer f j).card = f.choose j := by simp [layer]
  rw [← size]
  exact (Nat.sub_le_sub_left e _).trans (le_card_sdiff _ _)

/-- Two opposite demands cannot both fire when an earlier satisfied
clause is contained in their resolvent. A literal here can be any type. -/
theorem no_conflict {α : Type} [DecidableEq α] (value : α → Prop)
    (left right earlier : Finset α) (sub : earlier ⊆ left ∪ right)
    (ok : ∃ i ∈ earlier, value i) :
    ¬ ((∀ i ∈ left, ¬value i) ∧ (∀ i ∈ right, ¬value i)) := by
  obtain ⟨i, hi, vi⟩ := ok
  rintro ⟨l,r⟩
  exact (mem_union.mp (sub hi)).elim (fun h => l _ h vi) (fun h => r _ h vi)

/-- For a completed history with j core deviations and no suffix deviations,
the ideal mass times the three integer factors is exactly one. -/
theorem two_class_weight (g : Predictor 2) (s : List Bool) {j t : ℕ} (hj : j ≤ f)
    (a : count g 0 true s = j) (b : count g 0 false s = f-j)
    (c : count g 1 true s = 0) (d : count g 1 false s = t) :
    path g (ideal g) s * ((f.choose j:ℝ) * (f+1:ℝ) * (t+1:ℝ)) = 1 := by
  rw [ideal_path, Fin.prod_univ_two, a,b,c,d]
  have h := shell j (f-j)
  rw [Nat.add_sub_of_le hj, ← Nat.cast_add, Nat.add_sub_of_le hj] at h
  have z := shell 0 t
  simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero] at z
  calc
    _ = (weight j (f-j) * f.choose j * (f+1:ℝ)) * (weight 0 t * (t+1:ℝ)) := by ring
    _ = 1 := by rw [h, z, one_mul]

/-- Extension is a separate obligation: inject the surviving core choices
into actual accepted histories with the specified two groups of decisions. -/
theorem counted_event (g : Predictor 2) (C : Finset (Pattern f)) {j t : ℕ}
    {lower : ℕ} (lower_le : lower ≤ (good j C).card)
    (hj : j ≤ f) (hm : 0 < f+t) {D : ℝ} (size : 2*((f+t:ℕ):ℝ)*((f+t:ℕ)+1:ℝ) ≤ D)
    (A : Finset (List Bool)) (extend : Finset (Fin f) → List Bool)
    (inj : Set.InjOn extend ↑(good j C))
    (spec : ∀ s ∈ good j C, extend s ∈ A ∧ (extend s).length = f+t ∧
        count g 0 true (extend s) = j ∧ count g 0 false (extend s) = f-j ∧
        count g 1 true (extend s) = 0 ∧ count g 1 false (extend s) = t)
    (len : ∀ s ∈ A, s.length = f+t) :
    (lower : ℝ) ≤
      2 * ((f.choose j:ℝ) * (f+1:ℝ) * (t+1:ℝ)) * ∑ s ∈ A, path g (finite g D) s := by
  let I := (good j C).image extend
  have incl : I ⊆ A := by
    rintro _ h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact (spec _ hs).1
  have bound : lower ≤ I.card := by
    unfold I
    rw [card_image_iff.mpr inj]
    exact lower_le
  have pos (s) (hs : s ∈ A) : 0 ≤ path g (finite g D) s := by
    have h := half_history g hm size s (len _ hs)
    linarith [path_nonneg g s]
  let B := (f.choose j:ℝ) * (f+1:ℝ) * (t+1:ℝ)
  have each (u) (hu : u ∈ I) : (1:ℝ) ≤ 2*B * path g (finite g D) u := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    obtain ⟨_,l,a,b,c,d⟩ := spec _ hs
    have e := two_class_weight g (extend s) hj a b c d
    have r := mul_le_mul_of_nonneg_right (half_history g hm size _ l)
      (show 0 ≤ B by unfold B; positivity)
    change path g (ideal g) (extend s) * B = 1 at e
    linarith
  have sum := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at sum
  have h := sum_le_sum_of_subset_of_nonneg incl (fun s hs _ => pos s hs)
  exact le_trans (by exact_mod_cast bound : (lower : ℝ) ≤
    (I.card:ℝ)) (sum.trans (mul_le_mul_of_nonneg_left h (by unfold B; positivity : 0 ≤ 2*B)))

theorem layer_event (g : Predictor 2) (C : Finset (Pattern f)) {j t : ℕ}
    (hj : j ≤ f) (hm : 0 < f+t) {D : ℝ} (size : 2*((f+t:ℕ):ℝ)*((f+t:ℕ)+1:ℝ) ≤ D)
    (A : Finset (List Bool)) (extend : Finset (Fin f) → List Bool)
    (inj : Set.InjOn extend ↑(good j C))
    (spec : ∀ s ∈ good j C, extend s ∈ A ∧ (extend s).length = f+t ∧
        count g 0 true (extend s) = j ∧ count g 0 false (extend s) = f-j ∧
        count g 1 true (extend s) = 0 ∧ count g 1 false (extend s) = t)
    (len : ∀ s ∈ A, s.length = f+t) :
    ((f.choose j - ∑ c ∈ C, charge j c : ℕ) : ℝ) ≤
      2 * ((f.choose j:ℝ) * (f+1:ℝ) * (t+1:ℝ)) * ∑ s ∈ A, path g (finite g D) s := 
  counted_event g C (layer_bound j C) hj hm size A extend inj spec len

end LayerSAT

/-! Suffix extension on signed clauses. A literal (i,b) is true iff
the assignment at i equals b. An earlier clause includes no variable ≥ i. -/
namespace LayerSAT.Suffix
open Finset
abbrev Lit := ℕ × Bool
abbrev Clause := Finset Lit
abbrev Assignment := ℕ → Bool

def Holds (a : Assignment) (C : Clause) := ∃ u ∈ C, a u.1 = u.2
def Earlier (i : ℕ) (C : Clause) := ∀ u ∈ C, u.1 < i
def PrefixOK (F : Finset Clause) (i : ℕ) (a : Assignment) :=
  ∀ C ∈ F, Earlier i C → Holds a C

/-- At step i, a positive or negative last literal becomes mandatory. -/
def Need (F : Finset Clause) (a : Assignment) (i : ℕ) (b : Bool) :=
  ∃ C : Clause, insert (i,b) C ∈ F ∧ Earlier i C ∧ ¬Holds a C

/-- Check every opposing pair. Its residual union must be tautological
or contain an earlier clause. -/
def Safe (F : Finset Clause) (i : ℕ) :=
  ∀ L R : Clause, insert (i,true) L ∈ F → insert (i,false) R ∈ F →
    Earlier i L → Earlier i R →
    (∃ j, (j,true) ∈ L ∪ R ∧ (j,false) ∈ L ∪ R) ∨ (∃ C ∈ F, C ⊆ L ∪ R)

theorem compatible {F : Finset Clause} {i : ℕ} {a : Assignment}
    (safe : Safe F i) (ok : PrefixOK F i a) : ¬ (Need F a i true ∧ Need F a i false) := by
  rintro ⟨⟨L,hl,el,nl⟩,⟨R,hr,er,nr⟩⟩
  have no : ¬Holds a (L ∪ R) := by
    rintro ⟨u,hu,v⟩
    exact (mem_union.mp hu).elim (fun h => nl ⟨u,h,v⟩) (fun h => nr ⟨u,h,v⟩)
  apply no
  rcases safe L R hl hr el er with ⟨j,jt,jf⟩ | ⟨C,hC,sub⟩
  · cases e : a j
    · exact ⟨_,jf,e⟩
    · exact ⟨_,jt,e⟩
  · have ec : Earlier i C := fun u hu =>
      (mem_union.mp (sub hu)).elim (el u) (er u)
    obtain ⟨u,hu,v⟩ := ok C hC ec
    exact ⟨u,sub hu,v⟩

open Classical in
def chooseBit (F : Finset Clause) (a : Assignment) (i : ℕ) :=
  if Need F a i true then true else false

theorem step_ok {F : Finset Clause} {i : ℕ} {a : Assignment}
    (safe : Safe F i) (ok : PrefixOK F i a) :
    PrefixOK F (i+1) (Function.update a i (chooseBit F a i)) := by
  classical
  intro C hc e
  let L := C.filter (fun u => u.1 < i)
  have el : Earlier i L := fun _ h => (mem_filter.mp h).2
  by_cases h : Holds a L
  · obtain ⟨u,hu,v⟩ := h
    refine ⟨u,(mem_filter.mp hu).1,?_⟩
    rwa [Function.update_of_ne (el u hu).ne]
  have must (b : Bool) (mem : (i,b) ∈ C) (abs : (i,!b) ∉ C) : Need F a i b := by
    have eq : insert (i,b) L = C := by
      ext u
      rw [mem_insert]
      constructor
      · rintro (rfl | hL)
        · exact mem
        · exact (mem_filter.mp hL).1
      · intro hu
        by_cases v : u.1 < i
        · exact Or.inr (mem_filter.mpr ⟨hu,v⟩)
        have ui := e u hu
        have eq : u.1 = i := by omega
        have ub : u.2 = b := by
          by_contra ne
          have un : u.2 = !b := by cases q : u.2 <;> cases b <;> simp_all
          exact abs (show (i,!b) ∈ C from (Prod.ext eq un : u = (i,!b)) ▸ hu)
        exact Or.inl (Prod.ext eq ub)
    exact ⟨L,eq.symm ▸ hc,el,h⟩
  have avail : (i,true) ∈ C ∨ (i,false) ∈ C := by
    by_contra! n
    have sub : C ⊆ L := by
      intro u hu
      refine mem_filter.mpr ⟨hu,?_⟩
      have ui := e u hu
      by_contra! v
      have eq : u.1 = i := by omega
      have hz : (i,u.2) ∈ C := (Prod.ext eq rfl : u = (i,u.2)) ▸ hu
      cases q : u.2
      · rw [q] at hz
        exact n.2 hz
      · rw [q] at hz
        exact n.1 hz
    obtain ⟨u,hu,v⟩ := ok C hc (fun u hu => el u (sub hu))
    exact h ⟨u,sub hu,v⟩
  refine ⟨(i,chooseBit F a i),?_,Function.update_self _ _ _⟩
  unfold chooseBit
  split
  · next pos =>
    apply Classical.byContradiction
    intro neg
    exact compatible safe ok ⟨pos,must false (avail.resolve_left neg) neg⟩
  · next neg =>
    apply Classical.byContradiction
    intro pos
    exact neg (must true (avail.resolve_right pos) pos)

def extend (F : Finset Clause) (f : ℕ) (a : Assignment) : ℕ → Assignment
  | 0 => a
  | t+1 =>
    let prev := extend F f a t
    Function.update prev (f+t) (chooseBit F prev (f+t))

theorem extension {F : Finset Clause} {f : ℕ} {a : Assignment}
    (ok : PrefixOK F f a) (t : ℕ) (safe : ∀ j < t, Safe F (f+j)) :
    PrefixOK F (f+t) (extend F f a t) ∧ ∀ j < f, extend F f a t j = a j := by
  induction t with
  | zero => exact ⟨ok,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨h,e⟩ := ih (fun j hj => safe j (by omega))
    refine ⟨step_ok (safe t (by omega)) h,?_⟩
    intro j hj
    exact (Function.update_of_ne (show j ≠ f+t by omega) _ _).trans (e j hj)

end LayerSAT.Suffix

namespace LayerSAT

/-- A single common deviation probability cannot both satisfy many
positive pairs and respect all required suffix choices. -/
theorem shared_decay {q : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) (n : ℕ) :
    (1 - (1-q)^2)^n * (1-q)^n ≤ (1/2:ℝ)^n := by
  rw [← mul_pow]
  have p : 0 ≤ 1-q := by linarith
  have pp : 0 ≤ 1-(1-q)^2 := sub_nonneg.mpr (pow_le_one₀ p (by linarith))
  apply pow_le_pow_left₀ (mul_nonneg pp p) _ n
  nlinarith [mul_nonneg (sq_nonneg q) p, sq_nonneg (2*q-1)]

/-- If splitting the prefix does not increase total charges, some child
retains a strict surplus. -/
theorem keep_surplus {n n₀ n₁ b b₀ b₁ : ℕ} (split : n = n₀+n₁)
    (charges : b₀+b₁ ≤ b) (ok : b < n) : b₀ < n₀ ∨ b₁ < n₁ := by omega

end LayerSAT

namespace LayerSAT
variable {α : Type} [DecidableEq α]

/-- Earlier clauses are in the tail. -/
def cover : List (Finset α) → Finset α
  | [] => ∅
  | s :: xs => s ∪ cover xs

def net : List (Finset α) → ℕ
  | [] => 0
  | s :: xs => (s.card - xs.toFinset.sup (fun t => (s ∩ t).card)) + net xs

theorem cover_mem {s : Finset α} {xs : List (Finset α)} (h : s ∈ xs) :
    s ⊆ cover xs := by
  induction xs with
  | nil => simp at h
  | cons t ts ih =>
    rw [cover]
    rcases List.mem_cons.mp h with rfl | h'
    · exact subset_union_left
    · exact (ih h').trans subset_union_right

theorem overlap_bound (xs : List (Finset α)) : (cover xs).card ≤ net xs := by
  induction xs with
  | nil => simp [cover, net]
  | cons s xs ih =>
    rw [cover, net]
    have hi : xs.toFinset.sup (fun t => (s ∩ t).card) ≤ (s ∩ cover xs).card := by
      apply Finset.sup_le
      intro t ht
      exact card_le_card (inter_subset_inter (Finset.Subset.refl s)
        (cover_mem (List.mem_toFinset.mp ht)))
    have eq := card_union_add_card_inter s (cover xs)
    omega

theorem remaining_bound (U : Finset α) (xs : List (Finset α)) :
    U.card - net xs ≤ (U \ cover xs).card :=
  (Nat.sub_le_sub_left (overlap_bound xs) _).trans (le_card_sdiff _ _)

end LayerSAT
