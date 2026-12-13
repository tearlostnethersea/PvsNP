import ContinuousFlow

/-!
# 续稿：等分—累积质量换算与判据引理

本文件补充 `ContinuousFlowII.md` 第 1、2、3 节中的局部证明：

* `image_length`      累积映射把区间映成其质量（牛顿–莱布尼茨）
* `image_length_eq`   区间质量为 `q` 时，累积坐标为 `q`
* `flat_profile`      分段常值 profile 的积分恰为 `q`
* `log_mass`          单解概率乘积的对数等于对数之和
* `gap_scale`         分离度 `ln(H/L)` 对整体缩放不变

* `cell_nested`、`readout_refinement`  两层累积区间嵌套与唯一读出
-/
noncomputable section
open MeasureTheory

namespace ContinuousFlowII

/-- 若 `F' = f`，则 `F y - F x` 等于 `f` 在 `[x,y]` 上的积分。
这是引理 2 的换算基础：角坐标 `A` 把每个读出区间映成质量区间。 -/
theorem image_length {f F : ℝ → ℝ} {x y : ℝ}
    (hint : IntervalIntegrable f volume x y)
    (hd : ∀ z ∈ Set.uIcc x y, HasDerivAt F (f z) z) :
    F y - F x = ∫ u in x..y, f u :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm

/-- 引理 2 的换算：区间质量为 `q` 时，累积坐标下该区间的长度也是 `q`。 -/
theorem image_length_eq {f F : ℝ → ℝ} {x y q : ℝ}
    (hint : IntervalIntegrable f volume x y)
    (hd : ∀ z ∈ Set.uIcc x y, HasDerivAt F (f z) z)
    (mass : (∫ u in x..y, f u) = q) :
    F y - F x = q := by
  calc F y - F x = ∫ u in x..y, f u := image_length hint hd
    _ = q := mass

/-- 分段常值 profile：在长度为 `y - x` 的区间上取常值 `q / (y - x)`，
积分恰为 `q`。这是第 3.2 节的规范 density。 -/
theorem flat_profile {x y q : ℝ} (hxy : y ≠ x) :
    (∫ _ in x..y, q / (y - x)) = q := by
  have h : y - x ≠ 0 := sub_ne_zero.mpr hxy
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  exact mul_div_cancel₀ q h

/-- 命题 1 的乘积侧：单解概率的乘积取对数等于对数之和。
配合 `Real.exp` 的单调性即得累计对数损失判据。 -/
theorem log_mass {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i) :
    Real.log (∏ i, p i) = ∑ i, Real.log (p i) := by
  simpa using Real.log_prod (s := Finset.univ) (f := p) (fun i _ => (hp i).ne')

/-- 分离度 `ln(H/L)` 对整体缩放 `f ↦ c f` 不变。 -/
theorem gap_scale {c H L : ℝ} (hc : 0 < c) (hH : 0 < H) (hL : 0 < L) :
    Real.log (c * H) - Real.log (c * L) = Real.log H - Real.log L := by
  rw [Real.log_mul hc.ne' hH.ne', Real.log_mul hc.ne' hL.ne']
  ring


/-! 第 2.4 节。用两层各自的全局累积和定义区间。
父映射单调表示后继按父节点分块，允许任意删去零质量节点。 -/
section Layers
open Finset
variable {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]

def cell (w : α → ℝ) (a : α) : Set ℝ :=
  Set.Ico (∑ b with b < a, w b) (∑ b with b ≤ a, w b)

theorem cell_end (w : α → ℝ) (a : α) :
    (∑ b with b ≤ a, w b) = (∑ b with b < a, w b) + w a := by
  have e : univ.filter (· ≤ a) = insert a (univ.filter (· < a)) := by
    ext b
    simp [le_iff_eq_or_lt]
  rw [e, sum_insert (by simp), add_comm]

theorem cell_width (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (a : α) :
    volume.real (cell w a) = w a := by
  rw [cell, Real.volume_real_Ico, cell_end, add_sub_cancel_left, max_eq_left (hw a)]

private theorem cell_cover (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (s : Finset α) (low : ∀ a ∈ s, ∀ b, b < a → b ∈ s) :
    (⋃ a ∈ (s : Set α), cell w a) = Set.Ico 0 (∑ a ∈ s, w a) := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | step a s lt ih =>
    have ha : a ∉ s := fun h => (lt a h).false
    have e : univ.filter (· < a) = s := by
      ext b
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => (mem_insert.mp (low a (mem_insert_self _ _) b h)).resolve_left h.ne,
        lt b⟩
    have down : ∀ i ∈ s, ∀ j, j < i → j ∈ s := by
      intro i hi j hj
      rw [← e]
      exact mem_filter.mpr ⟨mem_univ _, hj.trans (lt i hi)⟩
    rw [coe_insert, Set.biUnion_insert, ih down, Set.union_comm, cell, cell_end, e,
      sum_insert ha, add_comm (w a)]
    exact Set.Ico_union_Ico_eq_Ico (sum_nonneg (fun i _ => hw i))
      (le_add_of_nonneg_right (hw a))

theorem cell_unique (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (total : ∑ a, w a = 1)
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) : ∃! a, z ∈ cell w a := by
  have cover := cell_cover w hw univ (fun _ _ _ _ => mem_univ _)
  simp only [coe_univ, Set.mem_univ, Set.iUnion_true, total] at cover
  rw [← cover, Set.mem_iUnion] at hz
  obtain ⟨a, ha⟩ := hz
  refine ⟨a, ha, fun b hb => ?_⟩
  have sep (i j : α) (hi : z ∈ cell w i) (hj : z ∈ cell w j) (ij : i < j) : False := by
    refine (not_lt_of_ge hj.1) (hi.2.trans_le ?_)
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp h).2 ij⟩) (fun c _ _ => hw c)
  exact le_antisymm (le_of_not_gt (sep a b ha hb)) (le_of_not_gt (sep b a hb ha))

omit [LinearOrder β] in
private theorem fiber_cut (w : α → ℝ) (v : β → ℝ) (π : β → α)
    (mass : ∀ a, (∑ b with π b = a, v b) = w a)
    (p : α → Prop) [DecidablePred p] :
    (∑ a with p a, w a) = ∑ b with p (π b), v b := by
  have maps : ∀ b ∈ univ.filter (fun b => p (π b)), π b ∈ univ.filter p :=
    fun b h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to maps v]
  refine sum_congr rfl ?_
  intro a ha
  rw [← mass]
  have hpa := (mem_filter.mp ha).2
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun e => ⟨e.symm ▸ hpa, e⟩, And.right⟩

/-- Independent cumulative partitions agree across a monotone, mass-preserving refinement. -/
theorem cell_nested (w : α → ℝ) (v : β → ℝ) (π : β → α)
    (order : Monotone π) (hv : ∀ b, 0 ≤ v b)
    (mass : ∀ a, (∑ b with π b = a, v b) = w a) (b : β) :
    cell v b ⊆ cell w (π b) := by
  unfold cell
  apply Set.Ico_subset_Ico
  · rw [fiber_cut w v π mass (· < π b)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (fun e => not_le.mpr (mem_filter.mp h).2 (order e))⟩)
      (fun c _ _ => hv c)
  · rw [fiber_cut w v π mass (· ≤ π b)]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr ⟨mem_univ _, order (mem_filter.mp h).2⟩) (fun c _ _ => hv c)

/-- A single phase picks a unique child and its unique parent, even at a cut. -/
theorem readout_refinement (w : α → ℝ) (v : β → ℝ) (π : β → α)
    (order : Monotone π) (hv : ∀ b, 0 ≤ v b)
    (mass : ∀ a, (∑ b with π b = a, v b) = w a) (total : ∑ a, w a = 1)
    {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃! b, z ∈ cell v b ∧ ∀ a, z ∈ cell w a ↔ a = π b := by
  have hw (a : α) : 0 ≤ w a := by
    rw [← mass a]
    exact sum_nonneg (fun b _ => hv b)
  have tv : ∑ b, v b = 1 := by
    rw [← sum_fiberwise univ π v]
    simp_rw [mass]
    exact total
  obtain ⟨b, hb, uniq⟩ := cell_unique v hv tv hz
  refine ⟨b, ⟨hb, fun a => ?_⟩, fun c hc => uniq c hc.1⟩
  have hp := cell_nested w v π order hv mass b hb
  exact ⟨fun ha => (cell_unique w hw total hz).unique ha hp, fun e => e.symm ▸ hp⟩

end Layers

end ContinuousFlowII
