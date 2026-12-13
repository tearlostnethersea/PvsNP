import ContinuousFlow

/-! Fixed binary policies. A node stores a conditional probability, so no
independence between token decisions is assumed. Contract deterministic
steps and remove zero-probability branches before building the tree.
The auxiliary law on live children is only a proof device. -/
noncomputable section
namespace FixedPolicy

inductive Trial where
  | done (accepted : Bool)
  | fork (leftProb : ℝ) (left right : Trial)

namespace Trial

def valid (d : ℝ) : Trial → Prop
  | .done _ => True
  | .fork p l r => d ≤ p ∧ p ≤ 1-d ∧ valid d l ∧ valid d r

def live : Trial → Bool
  | .done b => b
  | .fork _ l r => live l || live r

def mass : Trial → ℝ
  | .done b => if b then 1 else 0
  | .fork p l r => p * mass l + (1-p) * mass r

/-- Under the auxiliary law, probability of at most b one-live-child forks.
A dead root contributes zero. At a two-live-child fork keep the actual law. -/
def sparse : Trial → ℕ → ℝ
  | .done a, _ => if a then 1 else 0
  | .fork p l r, b =>
    if live l && live r then p * sparse l b + (1-p) * sparse r b
    else match b with
      | 0 => 0
      | n+1 => if live l then sparse l n else sparse r n

theorem dead_mass (T : Trial) (h : T.live = false) : T.mass = 0 := by
  induction T with
  | done a => simp [live] at h; simp [mass, h]
  | fork p l r il ir =>
    simp [live] at h
    simp [mass, il h.1, ir h.2]

variable {d : ℝ}

theorem mass_unit (hd : 0 ≤ d) (T : Trial) (v : T.valid d) : 0 ≤ T.mass ∧ T.mass ≤ 1 := by
  induction T with
  | done a => cases a <;> simp [mass]
  | fork p l r il ir =>
    obtain ⟨lo,hi,vl,vr⟩ := v
    obtain ⟨lp,lu⟩ := il vl
    obtain ⟨rp,ru⟩ := ir vr
    have a := hd.trans lo
    have b : 0 ≤ 1-p := by linarith
    rw [mass]
    exact ⟨add_nonneg (mul_nonneg a lp) (mul_nonneg b rp),
      by linarith [mul_le_mul_of_nonneg_left lu a, mul_le_mul_of_nonneg_left ru b]⟩

theorem sparse_unit (hd : 0 ≤ d) (T : Trial) (v : T.valid d) (b : ℕ) :
    0 ≤ T.sparse b ∧ T.sparse b ≤ 1 := by
  induction T generalizing b with
  | done a => cases a <;> simp [sparse]
  | fork p l r il ir =>
    obtain ⟨lo,hi,vl,vr⟩ := v
    rw [sparse.eq_def]
    dsimp only
    split
    · obtain ⟨lp,lu⟩ := il vl b
      obtain ⟨rp,ru⟩ := ir vr b
      have a := hd.trans lo
      have c : 0 ≤ 1-p := by linarith
      exact ⟨add_nonneg (mul_nonneg a lp) (mul_nonneg c rp),
        by linarith [mul_le_mul_of_nonneg_left lu a, mul_le_mul_of_nonneg_left ru c]⟩
    · cases b with
      | zero => simp
      | succ b =>
        simp only
        split
        · exact il vl b
        · exact ir vr b

private theorem one_child (hd : 0 ≤ d) {p : ℝ} (lo : d ≤ p) (hi : p ≤ 1-d)
    (T : Trial) (v : T.valid d)
    (ih : ∀ b, d^b * T.sparse b ≤ T.mass ∧ T.mass ≤ T.sparse b + (1-d)^(b+1))
    (b : ℕ) : let s := match b with | 0 => (0:ℝ) | n+1 => T.sparse n
              d^b * s ≤ p * T.mass ∧ p * T.mass ≤ s + (1-d)^(b+1) := by
  have hp := hd.trans lo
  have ⟨m,u⟩ := mass_unit hd T v
  cases b with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, pow_one]
    exact ⟨mul_nonneg hp m, by linarith [mul_le_mul_of_nonneg_left u hp]⟩
  | succ b =>
    dsimp
    obtain ⟨a,c⟩ := ih b
    have s := (sparse_unit hd T v b).1
    constructor
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left a hd).trans (mul_le_mul_of_nonneg_right lo m)
    · rw [pow_succ' _ (b+1)]
      have h := mul_le_mul_of_nonneg_left c (show 0 ≤ 1-d by linarith)
      linarith [mul_le_mul_of_nonneg_right hi m, mul_nonneg hd s]

/-- Two-sided finite cutoff estimate; includes trees with no successful leaf. -/
theorem sparse_bounds (hd : 0 ≤ d) (du : d ≤ 1) (T : Trial) (v : T.valid d) (b : ℕ) :
    d^b * T.sparse b ≤ T.mass ∧ T.mass ≤ T.sparse b + (1-d)^(b+1) := by
  induction T generalizing b with
  | done a =>
    have h := pow_le_one₀ hd du (n := b)
    have h' := pow_nonneg (sub_nonneg.mpr du) (b+1)
    cases a <;> simp [sparse, mass, h, h']
  | fork p l r il ir =>
    obtain ⟨lo,hi,vl,vr⟩ := v
    have hp := hd.trans lo
    have hq : 0 ≤ 1-p := by linarith
    rw [sparse.eq_def, mass]
    dsimp only
    by_cases hl : l.live = true
    · by_cases hr : r.live = true
      · simp only [hl, hr, Bool.and_self, ↓reduceIte]
        obtain ⟨a,c⟩ := il vl b
        obtain ⟨e,f⟩ := ir vr b
        constructor
        · linarith [mul_le_mul_of_nonneg_left a hp, mul_le_mul_of_nonneg_left e hq]
        · linarith [mul_le_mul_of_nonneg_left c hp, mul_le_mul_of_nonneg_left f hq]
      · have z := Bool.eq_false_iff.mpr hr
        have g := one_child hd lo hi l vl (il vl) b
        cases b <;> simpa [hl, z, dead_mass r z] using g
    · have z := Bool.eq_false_iff.mpr hl
      have a : d ≤ 1-p := by linarith
      have c : 1-p ≤ 1-d := by linarith
      have g := one_child hd a c r vr (ir vr) b
      cases b <;> simpa [z, dead_mass l z] using g

/-- A sufficient mass of cheap paths gives a certified restart count. -/
theorem sparse_restart (hd : 0 ≤ d) (du : d ≤ 1) (T : Trial) (v : T.valid d)
    (b R : ℕ) (h : Real.log 3 ≤ (R:ℝ) * (d^b * T.sparse b)) :
    2/3 ≤ ContinuousFlow.success T.mass R :=
  ContinuousFlow.adequate (mass_unit hd T v).2
    (h.trans (mul_le_mul_of_nonneg_left (sparse_bounds hd du T v b).1 (Nat.cast_nonneg _)))

theorem sparse_needed (hd : 0 ≤ d) (du : d ≤ 1) (T : Trial) (v : T.valid d)
    (b : ℕ) {p : ℝ} (hit : p ≤ T.mass) (tail : (1-d)^(b+1) ≤ p/2) :
    p/2 ≤ T.sparse b := by
  linarith [(sparse_bounds hd du T v b).2]

/-- Always take the larger probability, with ties going left. -/
def greedy : Trial → Bool
  | .done a => a
  | .fork p l r => if 1/2 ≤ p then greedy l else greedy r

/-- Only inspect choices along the deterministic run. This predicate
is a mathematical test, not a proposed test-time subroutine. -/
def preserves : Trial → Prop
  | .done _ => True
  | .fork p l r =>
    if 1/2 ≤ p then l.live = true ∧ preserves l else r.live = true ∧ preserves r

theorem greedy_live (T : Trial) (h : T.greedy = true) : T.live = true := by
  induction T with
  | done a => exact h
  | fork p l r il ir =>
    rw [greedy] at h
    split at h
    · simp [live, il h]
    · simp [live, ir h]

theorem greedy_iff (T : Trial) (h : T.live = true) :
    T.greedy = true ↔ T.preserves := by
  induction T with
  | done a => simpa [greedy, live, preserves] using h
  | fork p l r il ir =>
    rw [greedy, preserves]
    by_cases a : (1:ℝ)/2 ≤ p
    · simp only [a, ↓reduceIte]
      by_cases b : l.live = true
      · simp [b, il b]
      · simp [b, show l.greedy ≠ true from fun e => b (greedy_live l e)]
    · simp only [a, ↓reduceIte]
      by_cases b : r.live = true
      · simp [b, ir b]
      · simp [b, show r.greedy ≠ true from fun e => b (greedy_live r e)]

/-- An explicitly given bit string, after relabelling each correct edge left. -/
def copy : ℕ → Trial
  | 0 => .done true
  | n+1 => .fork (3/4) (copy n) (.done false)

theorem copy_readout (n : ℕ) :
    (copy n).greedy = true ∧ (copy n).mass = (3/4)^n := by
  induction n with
  | zero => simp [copy, greedy, mass]
  | succ n ih =>
    rw [copy, greedy, if_pos (by norm_num), mass, ih.1, ih.2, pow_succ']
    simp [mass]

theorem greedy_can_fail :
    let T := fork (3/4) (.done false) (.done true)
    T.greedy = false ∧ T.mass = 1/4 := by
  norm_num [greedy, mass]

/-- Number of accepted histories. Different traces of one decoded answer
must be counted separately. -/
def accepted : Trial → ℕ
  | .done b => if b then 1 else 0
  | .fork _ l r => l.accepted + r.accepted

/-- Every accepting path has at least n non-deterministic decisions.
Rejection can terminate early. -/
def depth : Trial → ℕ → Prop
  | .done b, n => b = true → n = 0
  | .fork _ l r, n => depth l (n-1) ∧ depth r (n-1)

theorem history_bound (hd : 0 ≤ d) (du : d ≤ 1) (T : Trial) (v : T.valid d)
    (n : ℕ) (long : T.depth n) :
    T.mass ≤ (T.accepted:ℝ) * (1-d)^n := by
  induction T generalizing n with
  | done a =>
    cases a with
    | false => simp [mass, accepted]
    | true => simp [mass, accepted, show n = 0 from long rfl]
  | fork p l r il ir =>
    obtain ⟨lo,hi,vl,vr⟩ := v
    obtain ⟨hl,hr⟩ := long
    have a := il vl (n-1) hl
    have b := ir vr (n-1) hr
    have u := (mass_unit hd l vl).1
    have w := (mass_unit hd r vr).1
    rw [mass, accepted, Nat.cast_add]
    cases n with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, mul_one] at a b ⊢
      linarith [mul_nonneg (hd.trans lo) w, mul_nonneg (show 0 ≤ 1-p by linarith) u]
    | succ n =>
      simp only [Nat.add_sub_cancel] at a b
      rw [pow_succ]
      have m := mul_le_mul_of_nonneg_right (add_le_add a b) (sub_nonneg.mpr du)
      linarith [mul_le_mul_of_nonneg_right hi u,
        mul_le_mul_of_nonneg_right (show 1-p ≤ 1-d by linarith) w]

/-- A local sufficient certificate. Remaining budget decreases whenever the
certificate retains only one side, even if the discarded side is also live. -/
def certified : Trial → ℕ → Prop
  | .done a, _ => a = true
  | .fork _ l r, n => (certified l n ∧ certified r n) ∨
      (0 < n ∧ (certified l (n-1) ∨ certified r (n-1)))

theorem certified_mass (hd : 0 ≤ d) (du : d ≤ 1) (T : Trial) (v : T.valid d)
    (n : ℕ) (cert : T.certified n) : d^n ≤ T.mass := by
  induction T generalizing n with
  | done a =>
    have e : a = true := cert
    simp only [mass, e, ↓reduceIte]
    exact pow_le_one₀ hd du
  | fork p l r il ir =>
    obtain ⟨lo,hi,vl,vr⟩ := v
    have a := hd.trans lo
    have b : d ≤ 1-p := by linarith
    have c := hd.trans b
    rw [mass]
    rcases cert with ⟨hl, hr⟩ | ⟨pos,h⟩
    · linarith [mul_le_mul_of_nonneg_left (il vl n hl) a,
        mul_le_mul_of_nonneg_left (ir vr n hr) c]
    · rw [show n = n-1+1 by omega, pow_succ']
      rcases h with hl | hr
      · exact le_add_of_le_of_nonneg
          (mul_le_mul lo (il vl _ hl) (pow_nonneg hd _) a)
          (mul_nonneg c (mass_unit hd r vr).1)
      · exact le_add_of_nonneg_of_le (mul_nonneg a (mass_unit hd l vl).1)
          (mul_le_mul b (ir vr _ hr) (pow_nonneg hd _) c)

end Trial

/-! Repeated binary votes. H may contain the full history and current bit
index. true denotes an erroneous vote relative to a fixed intended string.
A tie counts as a failure, and is impossible for odd block size. -/
namespace Votes
variable {H : Type} (err : H → ℝ) (step : H → Bool → H)

/-- Pay the continuation only if this block votes correctly. -/
def block (b : ℕ) (pay : H → ℝ) : ℕ → ℕ → H → ℝ
  | 0, j, h => if 2*j < b then pay h else 0
  | n+1, j, h => (1 - err h) * block b pay n j (step h false) +
      err h * block b pay n (j+1) (step h true)

def fail (b n j : ℕ) (h : H) := 1 - block err step b (fun _ => 1) n j h

theorem fail_step (b n j : ℕ) (h : H) :
    fail err step b (n+1) j h = (1-err h)*fail err step b n j (step h false) +
      err h * fail err step b n (j+1) (step h true) := by
  simp only [fail, block]
  ring

theorem fail_unit (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1)
    (b n j : ℕ) (h : H) :
    0 ≤ fail err step b n j h ∧ fail err step b n j h ≤ 1 := by
  induction n generalizing h j with
  | zero => simp only [fail, block]; split <;> norm_num
  | succ n ih =>
    rw [fail_step]
    have p := sub_nonneg.mpr (hi h)
    have q := lo h
    obtain ⟨a,c⟩ := ih j (step h false)
    obtain ⟨e,f⟩ := ih (j+1) (step h true)
    exact ⟨add_nonneg (mul_nonneg p a) (mul_nonneg q e),
      by linarith [mul_le_mul_of_nonneg_left c p, mul_le_mul_of_nonneg_left f q]⟩

/-- All remaining votes can be wrong with probability at least d^n. -/
theorem fail_floor {d : ℝ} (hd : 0 ≤ d) (lo : ∀ h, d ≤ err h) (hi : ∀ h, err h ≤ 1)
    (b n j : ℕ) (h : H) (enough : b ≤ 2*(j+n)) : d^n ≤ fail err step b n j h := by
  induction n generalizing h j with
  | zero => simp [fail, block, show ¬2*j < b by omega]
  | succ n ih =>
    rw [fail_step, pow_succ']
    have a := (fail_unit err step (fun s => hd.trans (lo s)) hi b n j (step h false)).1
    have c := ih (j+1) (step h true) (by omega)
    exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr (hi h)) a)
      (mul_le_mul (lo h) c (pow_nonneg hd _) (hd.trans (lo h)))

/-- Conditional moment estimate with multiplier 4 per erroneous vote.
This argument does not assume independent votes. -/
theorem fail_moment (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1/4)
    (b n j : ℕ) (h : H) :
    fail err step b n j h * 2^b ≤ (7/4)^n * 4^j := by
  induction n generalizing h j with
  | zero =>
    simp only [fail, block, pow_zero, one_mul]
    split
    · simp
    · next e =>
      rw [sub_zero, one_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ n ih =>
    rw [fail_step, add_mul, mul_assoc, mul_assoc, pow_succ' _ n]
    have a := mul_le_mul_of_nonneg_left (ih j (step h false))
      (show 0 ≤ 1 - err h by linarith [hi h])
    have c := mul_le_mul_of_nonneg_left (ih (j+1) (step h true)) (lo h)
    rw [pow_succ _ j] at c
    have x := mul_le_mul_of_nonneg_right (hi h)
      (show (0:ℝ) ≤ (7/4)^n * 4^j by positivity)
    linarith

theorem fail_ceiling (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1/4)
    (b : ℕ) (h : H) : fail err step b b 0 h ≤ (7/8)^b := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^b by positivity)
  rw [← mul_pow, show (7/8:ℝ)*2 = 7/4 by norm_num]
  simpa using fail_moment err step lo hi b b 0 h

theorem block_mono (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1)
    (b n j : ℕ) (h : H) {f g : H → ℝ} (le : ∀ s, f s ≤ g s) :
    block err step b f n j h ≤ block err step b g n j h := by
  induction n generalizing h j with
  | zero => simp only [block]; split <;> simp [le]
  | succ n ih =>
    rw [block, block]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr (hi h)))
      (mul_le_mul_of_nonneg_left (ih _ _) (lo h))

theorem block_const (b n j : ℕ) (h : H) (c : ℝ) :
    block err step b (fun _ => c) n j h = (1-fail err step b n j h)*c := by
  induction n generalizing h j with
  | zero => simp only [block, fail]; split <;> ring
  | succ n ih => rw [block, ih, ih, fail_step]; ring

def allCorrect (b : ℕ) : ℕ → H → ℝ
  | 0, _ => 1
  | m+1, h => block err step b (allCorrect b m) b 0 h

theorem blocks_upper {d : ℝ} (hd : 0 ≤ d) (du : d ≤ 1)
    (lo : ∀ h, d ≤ err h) (hi : ∀ h, err h ≤ 1)
    (b m : ℕ) (h : H) : allCorrect err step b m h ≤ (1-d^b)^m := by
  induction m generalizing h with
  | zero => simp [allCorrect]
  | succ m ih =>
    rw [allCorrect, pow_succ' _ m]
    apply le_trans (block_mono err step (fun s => hd.trans (lo s)) hi b b 0 h
      (g := fun _ => (1-d^b)^m) ih)
    rw [block_const]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (fail_floor err step hd lo hi b b 0 h (by omega)) _)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hd du)) _)

theorem blocks_lower (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1/4)
    (b m : ℕ) (h : H) : (1-(7/8:ℝ)^b)^m ≤ allCorrect err step b m h := by
  induction m generalizing h with
  | zero => simp [allCorrect]
  | succ m ih =>
    rw [allCorrect, pow_succ' _ m]
    apply le_trans _ (block_mono err step lo (fun s => by linarith [hi s]) b b 0 h
      (f := fun _ => (1-(7/8:ℝ)^b)^m) ih)
    rw [block_const]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (fail_ceiling err step lo hi b h) _)
      (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)

theorem enough_votes (lo : ∀ h, 0 ≤ err h) (hi : ∀ h, err h ≤ 1/4)
    (b m : ℕ) (h : H) {ε : ℝ} (budget : (m:ℝ) * (7/8:ℝ)^b ≤ ε) :
    1-ε ≤ allCorrect err step b m h := by
  have a := ContinuousFlow.upper (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 7/8)
    (by norm_num) (n := b)) m
  unfold ContinuousFlow.success at a
  exact le_trans (by linarith : 1-ε ≤ (1-(7/8:ℝ)^b)^m) (blocks_lower err step lo hi b m h)

theorem necessary_votes {d : ℝ} (hd : 0 ≤ d) (du : d ≤ 1)
    (lo : ∀ h, d ≤ err h) (hi : ∀ h, err h ≤ 1)
    (b m : ℕ) (h : H) {cost : ℝ}
    (hit : Real.exp (-cost) ≤ allCorrect err step b m h) : (m:ℝ)*d^b ≤ cost := by
  have a := ContinuousFlow.lower (pow_le_one₀ hd du (n := b)) m
  unfold ContinuousFlow.success at a
  have e := hit.trans (blocks_upper err step hd du lo hi b m h)
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (e.trans (by linarith)))

end Votes
end FixedPolicy
