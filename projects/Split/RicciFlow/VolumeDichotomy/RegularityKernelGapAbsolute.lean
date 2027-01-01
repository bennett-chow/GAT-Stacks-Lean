/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatGapKato
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing the Kato smoothing in the terminal spatial integral -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The regularized absolute value anchored at zero tends to the actual
absolute value, including at points of zero increment. -/
theorem tendsto_regularityHeatGapTest (z : ℝ) :
    Tendsto (fun n : ℕ => Real.smoothAbs (1/((n : ℝ)+1)) z -
      Real.smoothAbs (1/((n : ℝ)+1)) 0) atTop (𝓝 |z|) := by
  let η := fun n : ℕ => 1/((n : ℝ)+1)
  have hc : Tendsto (fun n => 2*η n) atTop (𝓝 0) := by
    simpa [η] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hz (n : ℕ) : 0 < η n := by dsimp only [η]; positivity
  have hlim (w : ℝ) : Tendsto (fun n => Real.smoothAbs (η n) w - |w|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun n => (Real.smoothAbs.sub_abs_mem_Icc (hz n) w).1)
      (fun n => (Real.smoothAbs.sub_abs_mem_Icc (hz n) w).2)
  have h1 := (hlim z).add_const |z|
  have h2 := hlim 0
  simpa only [sub_add_cancel,zero_add,abs_zero,sub_zero] using h1.sub h2

/-- Compact support and continuity of the two endpoint slices suffice to
pass to the true absolute increment against a possibly infinite global measure. -/
theorem tendsto_integral_regularityHeatGapTest
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (v : ℝ → M → ℝ) (a b : ℝ)
    {k : M → ℝ} (hk : Continuous k) (ha : Continuous (v a)) (hb : Continuous (v b))
    {K : Set M} (hK : IsCompact K) (hza : ∀ x ∉ K, v a x = 0) (hzb : ∀ x ∉ K, v b x = 0) :
    Tendsto (fun n : ℕ => ∫ x, regularityHeatGapTest (1/((n : ℝ)+1)) v a b x*k x ∂μ)
      atTop (𝓝 (∫ x, |v b x-v a x| * k x ∂μ)) := by
  let η := fun n : ℕ => 1/((n : ℝ)+1)
  let B := fun x => |v b x-v a x| * |k x|
  have hi : Integrable B μ := by
    apply ((hb.sub ha).abs.mul hk.abs).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hn
    exact hx (by simp [hza x hn,hzb x hn])
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ((((Real.smoothAbs.contDiff (η n)).continuous.comp
      (hb.sub ha)).sub continuous_const).mul hk).aestronglyMeasurable
  · exact hi
  · intro n
    apply ae_of_all _
    intro x
    dsimp only [B,regularityHeatGapTest]
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hl := (Real.smoothAbs.lipschitzWith (η n)).dist_le_mul (v b x - v a x) 0
    simpa only [Real.dist_eq, NNReal.coe_one,one_mul,sub_zero] using hl
  · exact ae_of_all _ fun x => (tendsto_regularityHeatGapTest (v b x-v a x)).mul_const (k x)

end RicciFlow.VolumeDichotomy
