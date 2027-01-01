/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzAlgebra
import CheegerColdingNaber.Analysis.FunctionalAnalysis.HilbertGluingEnergy

/-! Actual upper-slope estimates for cutoff interpolation. -/
noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- At a zero of a Lipschitz factor, the product slope only uses the value of
the continuous factor and the Lipschitz constant. -/
theorem pointwiseLipschitz_mul_le_of_eq_zero
    {χ F : X → ℝ} {B : ℝ≥0} (hχ : LipschitzWith B χ) {x : X}
    (hχx : χ x = 0) (hF : ContinuousAt F x) :
    pointwiseLipschitz (fun y => χ y * F y) x ≤ ENNReal.ofReal ((B : ℝ) * |F x|) := by
  have hb (δ : ℝ) (hδ : 0 < δ) :
      pointwiseLipschitz (fun y => χ y * F y) x ≤
        ENNReal.ofReal ((B : ℝ) * (|F x| + δ)) := by
    have hev : ∀ᶠ y in 𝓝 x, |F y| < |F x| + δ :=
      (hF.abs.tendsto.eventually (gt_mem_nhds (by linarith)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    apply pointwiseLipschitz_le_of_local_bound _ _ (by positivity) hr
    intro y hy
    have hFy := (hball (by simpa only [dist_comm] using hy)).le
    have hχy := hχ.dist_le_mul x y
    simp only [Real.dist_eq, hχx, zero_sub, abs_neg] at hχy
    simp only [Real.dist_eq, hχx, zero_mul, zero_sub, abs_neg, abs_mul]
    calc
      |χ y| * |F y| ≤ ((B : ℝ) * dist x y) * (|F x| + δ) :=
        mul_le_mul hχy hFy (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal ((B : ℝ) * (|F x| + δ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((B : ℝ) * |F x|))) := by
    have hh : Continuous (fun δ : ℝ => ENNReal.ofReal ((B : ℝ) * (|F x| + δ))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id))
    simpa only [add_zero] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  have hδevent : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact ge_of_tendsto ht (hδevent.mono fun δ hδ => hb δ hδ)

/-- The pointwise slope of a scalar cutoff mix is bounded by the convex
combination of the actual slopes and the scalar mismatch cost. -/
theorem pointwiseLipschitz_cutoff_mix_le
    {F G χ : X → ℝ} {A B D : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith B G) (hχ : LipschitzWith D χ)
    (x : X) (hχx : χ x ∈ Icc 0 1) :
    pointwiseLipschitz (fun y => G y + χ y * (F y - G y)) x ≤
      ENNReal.ofReal (χ x * (pointwiseLipschitz F x).toReal +
        (1 - χ x) * (pointwiseLipschitz G x).toReal + (D : ℝ) * |F x - G x|) := by
  let P := fun y => χ x * F y + (1 - χ x) * G y
  let Q := fun y => (χ y - χ x) * (F y - G y)
  have heq : (fun y => G y + χ y * (F y - G y)) = fun y => P y + Q y := by
    funext y
    dsimp [P, Q]
    ring
  rw [heq]
  have hχshift : LipschitzWith D (fun y => χ y - χ x) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hχ.dist_le_mul y z
  have hQ : pointwiseLipschitz Q x ≤ ENNReal.ofReal ((D : ℝ) * |F x - G x|) :=
    pointwiseLipschitz_mul_le_of_eq_zero hχshift (sub_self _)
      (hF.continuous.continuousAt.sub hG.continuous.continuousAt)
  have hP := pointwiseLipschitz_add_le (fun y => χ x * F y)
    (fun y => (1 - χ x) * G y) x
  have hfFin : pointwiseLipschitz F x ≠ ⊤ :=
    ne_of_lt ((hF.pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top)
  have hgFin : pointwiseLipschitz G x ≠ ⊤ :=
    ne_of_lt ((hG.pointwiseLipschitz_le x).trans_lt ENNReal.coe_lt_top)
  calc
    pointwiseLipschitz (fun y => P y + Q y) x ≤
        pointwiseLipschitz P x + pointwiseLipschitz Q x := pointwiseLipschitz_add_le _ _ _
    _ ≤ (pointwiseLipschitz (fun y => χ x * F y) x +
        pointwiseLipschitz (fun y => (1 - χ x) * G y) x) +
        ENNReal.ofReal ((D : ℝ) * |F x - G x|) := add_le_add hP hQ
    _ = _ := by
      rw [pointwiseLipschitz_const_mul, pointwiseLipschitz_const_mul,
        abs_of_nonneg hχx.1, abs_of_nonneg (sub_nonneg.mpr hχx.2)]
      simp only [ENNReal.ofReal_add (add_nonneg (mul_nonneg hχx.1 ENNReal.toReal_nonneg)
          (mul_nonneg (sub_nonneg.mpr hχx.2) ENNReal.toReal_nonneg))
          (by positivity : 0 ≤ (D : ℝ) * |F x - G x|),
        ENNReal.ofReal_add (mul_nonneg hχx.1 ENNReal.toReal_nonneg)
          (mul_nonneg (sub_nonneg.mpr hχx.2) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hχx.1,
        ENNReal.ofReal_mul (sub_nonneg.mpr hχx.2),
        ENNReal.ofReal_toReal hfFin, ENNReal.ofReal_toReal hgFin]
/-- Young's inequality gives the actual squared-slope cost of a cutoff mix. -/
theorem pointwiseLipschitz_cutoff_mix_sq_le
    {F G χ : X → ℝ} {A B D : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith B G) (hχ : LipschitzWith D χ)
    (x : X) (hχx : χ x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε) :
    (pointwiseLipschitz (fun y => G y + χ y * (F y - G y)) x).toReal ^ 2 ≤
      (1 + ε) * (χ x * (pointwiseLipschitz F x).toReal ^ 2 +
        (1 - χ x) * (pointwiseLipschitz G x).toReal ^ 2) +
        (1 + ε⁻¹) * (F x - G x) ^ 2 * (D : ℝ) ^ 2 := by
  let a := (pointwiseLipschitz F x).toReal
  let b := (pointwiseLipschitz G x).toReal
  let c := (D : ℝ) * |F x - G x|
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := by positivity
  have hn : 0 ≤ χ x * a + (1 - χ x) * b + c :=
    add_nonneg (add_nonneg (mul_nonneg hχx.1 ha)
      (mul_nonneg (sub_nonneg.mpr hχx.2) hb)) hc
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (pointwiseLipschitz_cutoff_mix_le hF hG hχ x hχx)
  rw [ENNReal.toReal_ofReal hn] at hs
  have hh := InnerProductSpace.norm_convex_mix_add_sq_le a b c hχx hε
  simp only [Real.norm_eq_abs, smul_eq_mul,
    abs_of_nonneg hn, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc] at hh
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hs 2
  apply hsq.trans
  convert hh using 1
  dsimp [a, b, c]
  rw [mul_pow, sq_abs]
  ring
end Metric
