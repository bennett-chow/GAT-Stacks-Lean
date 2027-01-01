/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NonnegativeMomentComponents
import RicciFlow.Analysis.Heat.Evolving.TimeDerivativeMoments
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import Mathlib.Tactic.FinCases

/-! # Components of the combined small test-function budget -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The source's combined weighted time-derivative and Hessian budget
bounds each component. Smoothness only within the original closed band
suffices for the actual ordinary derivatives in the conclusion. -/
theorem test_small_budget_components
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
    let D := fun t x => deriv (fun r => u r x) t
    let H₂ := fun t x => normSq0S (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (u t) x)
    (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D t x| + H₂ t x ∂ν t) ≤ δ →
    (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D t x| ∂ν t) ≤ δ ∧
      (∫ t in s..d, ∫ x, H₂ t x ∂ν t) ≤ δ := by
  dsimp only
  intro hbudget
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hbudget ⊢
    exact ⟨hbudget, hbudget⟩
  let g := S.family.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let D := fun t x => deriv (fun r => u r x) t
  let D' := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let H₂ := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
  let q : Fin 2 → ℝ → M → ℝ := ![fun t x => (Real.sqrt (T - t))⁻¹ * |D' t x|, H₂]
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn z hz
  have hHc : ContinuousOn (Function.uncurry H₂) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu
  have hwc : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
      (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
      (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
  have hqc : ∀ i, ContinuousOn (Function.uncurry (q i)) (Icc s d ×ˢ univ) := by
    intro i
    fin_cases i
    · exact hwc.mul hDc.abs
    · exact hHc
  have hq0 : ∀ i t, t ∈ Icc s d → ∀ x, 0 ≤ q i t x := by
    intro i t ht x
    fin_cases i
    · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _)
    · exact normSq0S_nonneg _ _ _ _
  have htransfer (F : ℝ → M → ℝ → ℝ) :
      (∫ t in s..d, ∫ x, F t x (D' t x) ∂ν t) =
        ∫ t in s..d, ∫ x, F t x (D t x) ∂ν t := by
    simp only [intervalIntegral.integral_of_le hsd, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [eventually_deriv_eq_derivWithin_Icc u s d] with t ht
    apply integral_congr_ae
    filter_upwards with x
    change F t x (derivWithin (fun r => u r x) (Icc s d) t) = _
    rw [← ht x]
  have hsum : (∫ t in s..d, ∫ x, ∑ i, q i t x ∂ν t) ≤ δ := by
    simp only [Fin.sum_univ_two, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D' t x| + H₂ t x ∂ν t) ≤ δ
    rw [htransfer (fun t x y => (Real.sqrt (T - t))⁻¹ * |y| + H₂ t x)]
    exact hbudget
  have h₀ := (nonnegative_moment_component_time_integrable_and_le_sum hK hg has hsd hdT hTb
    p q hqc hq0 0).2.trans hsum
  have h₁ := (nonnegative_moment_component_time_integrable_and_le_sum hK hg has hsd hdT hTb
    p q hqc hq0 1).2.trans hsum
  change (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |D' t x| ∂ν t) ≤ δ at h₀
  rw [htransfer (fun t _ y => (Real.sqrt (T - t))⁻¹ * |y|)] at h₀
  exact ⟨h₀, h₁⟩

end DifferentialGeometry.PDE.RicciFlow
