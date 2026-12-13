import ContinuousFlow

/-!
# 续稿：等分—累积质量换算与判据引理

本文件补充 `ContinuousFlowII.md` 第 1、2、3 节中的五条引理：

* `image_length`      累积映射把区间映成其质量（牛顿–莱布尼茨）
* `image_length_eq`   区间质量为 `q` 时，累积坐标为 `q`
* `flat_profile`      分段常值 profile 的积分恰为 `q`
* `log_mass`          单解概率乘积的对数等于对数之和
* `gap_scale`         分离度 `ln(H/L)` 对整体缩放不变

注意：本文件已在 Lean 4.19.0 + mathlib v4.19.0 下编译通过
（`-DwarningAsError=true`），审计记录见 `continuous2-verification.txt`。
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

end ContinuousFlowII
