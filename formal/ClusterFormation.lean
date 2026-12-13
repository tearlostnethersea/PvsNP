import Mathlib.Topology.Instances.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Circular data are cut at the beginning of the first target. Separation
is witnessed by two low points, one on each route between selected peaks. -/
noncomputable section
open MeasureTheory Set
namespace ClusterFormation

theorem peak {a b t : ℝ} {f : ℝ → ℝ} (ab : a ≤ b) (cf : Continuous f)
    (mass : t * (b-a) < ∫ x in a..b, f x) :
    ∃ x ∈ Icc a b, t < f x := by
  by_contra! h
  have e := intervalIntegral.integral_mono_on (μ := volume) ab (cf.intervalIntegrable a b)
    (intervalIntegrable_const (c := t)) h
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at e
  exact (not_lt.mpr e) mass

theorem bridge {a b t : ℝ} {f : ℝ → ℝ} (ab : a < b) (cf : Continuous f)
    (high : ∀ x ∈ Icc a b, t < f x) :
    t * (b-a) < ∫ x in a..b, f x := by
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => t) ab continuousOn_const cf.continuousOn
    (fun x h => (high x ⟨h.1.le,h.2⟩).le)
    ⟨a,⟨le_rfl,ab.le⟩,high a ⟨le_rfl,ab.le⟩⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at e
  exact e

theorem low_point {a b t : ℝ} {f : ℝ → ℝ} (ab : a < b) (cf : Continuous f)
    (mass : (∫ x in a..b, f x) ≤ t * (b-a)) :
    ∃ x ∈ Icc a b, f x ≤ t := by
  by_contra! h
  exact (not_lt.mpr mass) (bridge ab cf h)

def Split (f : ℝ → ℝ) (t p q : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ p ∧ p < x ∧ x < q ∧ q < y ∧ y ≤ 1 ∧
    f x ≤ t ∧ f y ≤ t ∧ t < f p ∧ t < f q

variable {k : ℕ}
structure Layout (k : ℕ) where
  a : Fin k → ℝ
  b : Fin k → ℝ
  c : Fin k → ℝ
  zero_le : ∀ i, 0 ≤ a i
  end_le : ∀ i, c i ≤ 1
  target : ∀ i, a i < b i
  gap : ∀ i, b i < c i
  order : ∀ i j, i < j → c i ≤ a j

variable (L : Layout k) (f : ℝ → ℝ) (t : ℝ)
def length (i : Fin k) := L.c i - L.b i
def outside (i : Fin k) := ∫ x in L.b i..L.c i, f x
def blocked : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∃ x ∈ Icc (L.b i) (L.c i), f x ≤ t)

lemma blocked_iff (i : Fin k) :
    i ∈ blocked L f t ↔ ∃ x ∈ Icc (L.b i) (L.c i), f x ≤ t := by
  classical
  simp [blocked]

theorem blocked_separate (cf : Continuous f)
    (mass : ∀ i, t * (L.b i - L.a i) < ∫ x in L.a i..L.b i, f x) :
    ∃ p : Fin k → ℝ, (∀ i, p i ∈ Icc (L.a i) (L.b i) ∧ t < f (p i)) ∧
    ∀ i ∈ blocked L f t, ∀ j ∈ blocked L f t, i < j → Split f t (p i) (p j) := by
  have ex (i : Fin k) := peak (L.target i).le cf (mass i)
  choose p hp h using ex
  refine ⟨p,fun i => ⟨hp i,h i⟩,?_⟩
  intro i hi j hj ij
  obtain ⟨x,hx,fx⟩ := (blocked_iff L f t i).mp hi
  obtain ⟨y,hy,fy⟩ := (blocked_iff L f t j).mp hj
  have xp : p i ≠ x := fun e => (ne_of_lt (fx.trans_lt (h i))) (congrArg f e.symm)
  have xq : x ≠ p j := fun e => (ne_of_lt (fx.trans_lt (h j))) (congrArg f e)
  have yq : p j ≠ y := fun e => (ne_of_lt (fy.trans_lt (h j))) (congrArg f e.symm)
  exact ⟨x,y,(L.zero_le i).trans (hp i).1,
      lt_of_le_of_ne ((hp i).2.trans hx.1) xp,
      lt_of_le_of_ne ((hx.2.trans (L.order i j ij)).trans (hp j).1) xq,
      lt_of_le_of_ne ((hp j).2.trans hy.1) yq,hy.2.trans (L.end_le j),fx,fy,h i,h j⟩

theorem bridge_budget (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    {B : ℝ} (budget : ∑ i, outside L f i ≤ B)
    {J : Finset (Fin k)} (ne : J.Nonempty) (free : ∀ i ∈ J, i ∉ blocked L f t) :
    t * (∑ i ∈ J, length L i) < B := by
  have h (i : Fin k) (hi : i ∈ J) : t * length L i < outside L f i := by
    apply bridge (L.gap i) cf
    intro x hx
    by_contra! hx'
    exact free i hi ((blocked_iff L f t i).mpr ⟨x,hx,hx'⟩)
  have a : ∀ i, 0 ≤ outside L f i :=
    fun i => intervalIntegral.integral_nonneg (L.gap i).le (fun x _ => nn x)
  rw [Finset.mul_sum]
  exact (Finset.sum_lt_sum_of_nonempty ne h).trans_le
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun i _ _ => a i)).trans budget)

theorem count_bound (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    {B : ℝ} (budget : ∑ i, outside L f i ≤ B)
    {j : ℕ} (hj : 0 < j)
    (cost : ∀ J : Finset (Fin k), J.card = j → B ≤ t * ∑ i ∈ J, length L i) :
    k + 1 ≤ (blocked L f t).card + j := by
  classical
  let A := blocked L f t
  have hcard : A.card + Aᶜ.card = k := by simp
  by_contra h0
  have h : A.card + j < k + 1 := lt_of_not_ge h0
  obtain ⟨J,hJ,size⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (show j ≤ Aᶜ.card by omega)
  have ne : J.Nonempty := Finset.card_pos.mp (by omega)
  have e := bridge_budget L f t cf nn budget ne (fun _ hi => Finset.mem_compl.mp (hJ hi))
  exact (not_lt.mpr (cost J size)) e

theorem all_blocked (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    {B : ℝ} (budget : ∑ i, outside L f i ≤ B)
    (cost : ∀ i, B ≤ t * length L i) : blocked L f t = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  by_contra h
  have b := bridge_budget L f t cf nn budget (Finset.singleton_nonempty i)
    (by simpa using h)
  simp only [Finset.sum_singleton] at b
  exact (not_lt.mpr (cost i)) b

theorem plateau {S H B t : ℝ} (nonneg : 0 ≤ S) (hi : t < H) (slack : t*S < B) :
    ∃ h : ℝ, t < h ∧ h < H ∧ h*S < B := by
  have a : 0 < S + 1 := by linarith
  obtain ⟨e,ep,ee⟩ := exists_between
    (lt_min (sub_pos.mpr hi) (div_pos (sub_pos.mpr slack) a))
  obtain ⟨b,c⟩ := lt_min_iff.mp ee
  have d := (lt_div_iff₀ a).mp c
  exact ⟨t+e,by linarith,by linarith,by nlinarith⟩

theorem threshold {B g H : ℝ} (hg : 0 < g) :
    (∃ t : ℝ, B ≤ t*g ∧ t < H) ↔ B < H*g := by
  constructor
  · rintro ⟨t,ht,th⟩
    exact ht.trans_lt (mul_lt_mul_of_pos_right th hg)
  · intro h
    exact ⟨B/g,le_of_eq (div_mul_cancel₀ _ hg.ne').symm,(div_lt_iff₀ hg).mpr h⟩

theorem noise_margin {p q e t H L p' q' : ℝ}
    (hp : H ≤ p) (hq : q ≤ L) (pe : |p'-p| ≤ e) (qe : |q'-q| ≤ e)
    (lo : L + e ≤ t) (hi : t < H - e) : q' ≤ t ∧ t < p' := by
  constructor <;> linarith [(abs_le.mp pe).1,(abs_le.mp qe).2]

theorem coverage {u l S : ℝ} {r : ℕ} (hl : l ≤ u)
    (q : Fin k → ℝ) (J : Finset (Fin k))
    (hot : ∀ i ∈ J, q i ≤ u) (cold : ∀ i ∉ J, q i ≤ l)
    (mass : S ≤ ∑ i, q i) (large : r*u + ((k:ℝ)-r)*l < S) : r < J.card := by
  classical
  have a : (∑ i ∈ J, q i) ≤ (J.card:ℝ) * u := by
    simpa using Finset.sum_le_sum (s := J) hot
  have b : (∑ i ∈ Jᶜ, q i) ≤ (Jᶜ.card:ℝ) * l := by
    simpa using Finset.sum_le_sum (s := Jᶜ)
      (fun i hi => cold i (Finset.mem_compl.mp hi))
  have c : (J.card:ℝ) + (Jᶜ.card:ℝ) = (k:ℝ) := by
    exact_mod_cast (show J.card + Jᶜ.card = k by simp)
  rw [← Finset.sum_add_sum_compl J] at mass
  by_contra! e
  have e' : (J.card:ℝ) ≤ (r:ℝ) := by exact_mod_cast e
  nlinarith [mul_nonneg (sub_nonneg.mpr e') (sub_nonneg.mpr hl),
    congrArg (fun v => v*l) c]

theorem collar_cost {n : ℕ} (hn : 0 < n) {B V t L r : ℝ}
    (q : Fin n → ℝ) (budget : ∑ i, q i ≤ B)
    (localCost : ∀ i, V * (t-L*r) < q i) : (n:ℝ)*V*(t-L*r) < B := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have e := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => localCost i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  rw [mul_assoc]
  exact e.trans_le budget

theorem separation_certificate (cf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (mass : ∀ i, t * (L.b i - L.a i) < ∫ x in L.a i..L.b i, f x)
    {B : ℝ} (budget : ∑ i, outside L f i ≤ B) {j : ℕ} (hj : 0 < j)
    (cost : ∀ J : Finset (Fin k), J.card = j → B ≤ t * ∑ i ∈ J, length L i) :
    ∃ (I : Finset (Fin k)) (p : Fin k → ℝ),
      k + 1 ≤ I.card + j ∧
      (∀ i, p i ∈ Icc (L.a i) (L.b i) ∧ t < f (p i)) ∧
      ∀ i ∈ I, ∀ l ∈ I, i < l → Split f t (p i) (p l) := by
  obtain ⟨p, hp, hs⟩ := blocked_separate L f t cf mass
  exact ⟨blocked L f t,p,count_bound L f t cf nn budget hj cost,hp,hs⟩

theorem background {G W h t R : ℝ} (w : 0 < W) (ht : t < h)
    (small : h*(G-W) < R) (avg : R ≤ t*G) (le : W ≤ G)
    (strict : R < t*G ∨ W < G) :
    ∃ b : ℝ, 0 < b ∧ b < t ∧ h*(G-W) + b*W = R := by
  refine ⟨(R-h*(G-W))/W, div_pos (sub_pos.mpr small) w, ?_, ?_⟩
  · rw [div_lt_iff₀ w]
    rcases strict with h1 | h2
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr le)]
    · nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h2)]
  · rw [div_mul_cancel₀ _ w.ne']
    ring

theorem equal_gap_threshold {α S K : ℝ} (ha : 0 < α) (hk : 0 < K) :
    1 - S < S/α * ((1-α)/K) ↔ K*α < S*(1+(K-1)*α) := by
  field_simp
  rw [lt_div_iff₀ (mul_pos ha hk)]
  constructor <;> intro h <;> nlinarith

abbrev Circle := AddCircle (1 : ℝ)

def highSet (F : Circle → ℝ) (t : ℝ) := {z | t < F z}

/-- Cut the circle at the first low point. In this chart q and p+1 straddle y. -/
theorem split_lift {F : Circle → ℝ} {t p q x y : ℝ}
    (hp : 0 ≤ p) (px : p < x) (xq : x < q) (hq1 : q < 1)
    (qy : q < y) (hy : y ≤ p + 1)
    (fx : F x ≤ t) (fy : F y ≤ t) (fp : t < F p) (fq : t < F q) :
    connectedComponentIn (highSet F t) (p : Circle) ≠
      connectedComponentIn (highSet F t) (q : Circle) := by
  let C := connectedComponentIn (highSet F t) (p : Circle)
  let u : Circle → ℝ := fun z => (AddCircle.equivIco (1:ℝ) x z).val
  have sub : C ⊆ highSet F t := connectedComponentIn_subset _ _
  have cont : ContinuousOn u C := by
    apply continuousOn_of_forall_continuousAt
    intro z hz
    have ne : z ≠ (x : Circle) := by
      rintro rfl
      exact (not_lt_of_ge fx) (sub hz)
    exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 x ne)
  have uq : u q = q := AddCircle.liftIco_coe_apply (f := id)
    (show q ∈ Ico x (x+1) from ⟨xq.le, by linarith⟩)
  have up : u p = p + 1 := by
    rw [← AddCircle.coe_add_period 1 p]
    exact AddCircle.liftIco_coe_apply (f := id)
      (show p + 1 ∈ Ico x (x+1) from ⟨by linarith, by linarith⟩)
  intro he
  have hq : (q : Circle) ∈ C := by
    unfold C
    rw [he]
    exact mem_connectedComponentIn fq
  have hmem : (p : Circle) ∈ C := mem_connectedComponentIn fp
  have mid : y ∈ Icc (u q) (u p) := by
    rw [uq, up]
    exact ⟨qy.le, hy⟩
  obtain ⟨z, hz, ez⟩ := isPreconnected_connectedComponentIn.intermediate_value hq hmem cont mid
  have zy : (y : Circle) = z := by
    rw [← ez]
    exact (AddCircle.equivIco (1:ℝ) x).symm_apply_apply z
  apply not_lt_of_ge fy
  change t < F (y : Circle)
  rw [zy]
  exact sub hz

theorem split_components {F : Circle → ℝ} {t p q : ℝ}
    (s : Split (fun u => F u) t p q) :
    connectedComponentIn (highSet F t) (p : Circle) ≠
      connectedComponentIn (highSet F t) (q : Circle) := by
  obtain ⟨x, y, hp, px, xq, qy, hy, fx, fy, fp, fq⟩ := s
  exact split_lift hp px xq (qy.trans_le hy) qy (by linarith) fx fy fp fq

variable (F : Circle → ℝ)

/-- Count distinct components meeting a target, allowing infinite cardinality. -/
def hitComponents : Set (Set Circle) :=
  {C | ∃ i : Fin k, ∃ x ∈ Icc (L.a i) (L.b i), t < F x ∧
    C = connectedComponentIn (highSet F t) (x : Circle)}

theorem blocked_components (cf : Continuous F)
    (mass : ∀ i, t * (L.b i - L.a i) < ∫ x in L.a i..L.b i, F x) :
    ((blocked L (fun x => F x) t).card : ℕ∞) ≤ (hitComponents L t F).encard := by
  let f : ℝ → ℝ := fun x => F x
  have c : Continuous f := cf.comp (AddCircle.continuous_mk' 1)
  obtain ⟨p, hp, hs⟩ := blocked_separate L f t c mass
  let g (i : Fin k) := connectedComponentIn (highSet F t) (p i : Circle)
  let I : Set (Fin k) := ↑(blocked L f t)
  have inj : InjOn g I := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact (split_components (F := F) (hs i hi j hj h) eq).elim
    · exact h
    · exact (split_components (F := F) (hs j hj i hi h) eq.symm).elim
  have sub : g '' I ⊆ hitComponents L t F := by
    rintro _ ⟨i, _, rfl⟩
    exact ⟨i, p i, (hp i).1, (hp i).2, rfl⟩
  have h := encard_le_encard sub
  rw [inj.encard_image, show I = ↑(blocked L f t) from rfl, encard_coe_eq_coe_finsetCard] at h
  exact h

/-- In a layout retaining only the above-threshold targets, a skipped target
whose mean is at most t blocks the entire intervening arc. -/
theorem blocked_of_cold (cf : Continuous f) {i : Fin k} {a b : ℝ}
    (ab : a < b) (left : L.b i ≤ a) (right : b ≤ L.c i)
    (mass : (∫ x in a..b, f x) ≤ t * (b-a)) : i ∈ blocked L f t := by
  obtain ⟨x,hx,h⟩ := low_point ab cf mass
  exact (blocked_iff L f t i).mpr ⟨x, ⟨left.trans hx.1, hx.2.trans right⟩, h⟩

/-- Maximum number of affordable gaps in E, capped at k-1. No tie-breaking needed. -/
def affordable (E : Finset (Fin k)) (B : ℝ) : ℕ :=
  (E.powerset.filter (fun J => J.card < k ∧ t * ∑ i ∈ J, length L i < B)).sup Finset.card

/-- Only gaps in E draw on this budget. The other arcs already contain a low point. -/
theorem restricted_circle_lower_bound (hk : 0 < k) (cf : Continuous F) (nn : ∀ z, 0 ≤ F z)
    (mass : ∀ i, t * (L.b i - L.a i) < ∫ x in L.a i..L.b i, F x)
    (E : Finset (Fin k)) (fixed : ∀ i ∉ E, i ∈ blocked L (fun x => F x) t)
    {B : ℝ} (budget : ∑ i ∈ E, outside L (fun x => F x) i ≤ B) :
    ((k - affordable L t E B : ℕ) : ℕ∞) ≤ (hitComponents L t F).encard := by
  classical
  let u : ℝ → ℝ := fun x => F x
  have c : Continuous u := cf.comp (AddCircle.continuous_mk' 1)
  by_cases h : k ≤ affordable L t E B + 1
  · have one : k - affordable L t E B ≤ 1 := by omega
    apply le_trans (show ((k - affordable L t E B : ℕ) : ℕ∞) ≤ 1 by exact_mod_cast one)
    let i : Fin k := ⟨0, hk⟩
    obtain ⟨x, hx, hi⟩ := peak (L.target i).le c (mass i)
    exact one_le_encard_iff_nonempty.mpr ⟨_, i, x, hx, hi, rfl⟩
  apply le_trans _ (blocked_components L t F cf mass)
  suffices d : k - affordable L t E B ≤ (blocked L u t).card by exact_mod_cast d
  let A := blocked L u t
  have card : A.card + Aᶜ.card = k := by simp
  change k - affordable L t E B ≤ A.card
  by_contra! small
  obtain ⟨J, sub, size⟩ := Finset.exists_subset_card_eq
    (s := Aᶜ) (show affordable L t E B + 1 ≤ Aᶜ.card by omega)
  have free (i) (hi : i ∈ J) : i ∉ blocked L u t := Finset.mem_compl.mp (sub hi)
  have incl : J ⊆ E := fun i hi => Classical.byContradiction fun he => free i hi (fixed i he)
  have cost : t * ∑ i ∈ J, length L i < B := by
    rw [Finset.mul_sum]
    have high (i) (hi : i ∈ J) : t * length L i < outside L u i := by
      apply bridge (L.gap i) c
      intro x hx
      by_contra! low
      exact free i hi ((blocked_iff L u t i).mpr ⟨x,hx,low⟩)
    have pos : J.Nonempty := Finset.card_pos.mp (by omega)
    exact (Finset.sum_lt_sum_of_nonempty pos high).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg incl
        (fun i _ _ => intervalIntegral.integral_nonneg (L.gap i).le (fun _ _ => nn _))).trans budget)
  have e : J.card ≤ affordable L t E B := by
    unfold affordable
    exact Finset.le_sup (f := Finset.card) (b := J)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr incl, by omega, cost⟩)
  omega

theorem circle_lower_bound (hk : 0 < k) (cf : Continuous F) (nn : ∀ z, 0 ≤ F z)
    (mass : ∀ i, t * (L.b i - L.a i) < ∫ x in L.a i..L.b i, F x)
    {B : ℝ} (budget : ∑ i, outside L (fun x => F x) i ≤ B) :
    ((k - affordable L t Finset.univ B : ℕ) : ℕ∞) ≤ (hitComponents L t F).encard :=
  restricted_circle_lower_bound L t F hk cf nn mass Finset.univ
    (fun i hi => (hi (Finset.mem_univ i)).elim) budget

end ClusterFormation
