/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NonnegativeMomentComponents
import RicciFlow.Analysis.Heat.Evolving.TimeDerivativeMoments
import RicciFlow.Analysis.Heat.Evolving.GradientMoment
import Mathlib.Tactic.FinCases

/-! # Components of the combined higher-moment test budget -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The source's combined higher-moment budget bounds the weighted eighth
moment, weighted fourth-gradient moment and ordinary time-derivative square.
All component integrability is derived from closed-band smoothness. -/
theorem test_large_budget_components
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let D := fun t x => deriv (fun r => u r x) t
    let U := fun t x => (T - t)⁻¹ ^ 5 * u t x ^ 8
    let G := fun t x => (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2
    (∫ t in s..d, ∫ x, U t x + G t x + D t x ^ 2 ∂ν t) ≤ A →
    (∫ t in s..d, ∫ x, U t x ∂ν t) ≤ A ∧
      (∫ t in s..d, ∫ x, G t x ∂ν t) ≤ A ∧
      (∫ t in s..d, ∫ x, D t x ^ 2 ∂ν t) ≤ A := by
  dsimp only
  intro hbudget
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same] at hbudget ⊢
    exact ⟨hbudget, hbudget, hbudget⟩
  let ν := fun t => conjugateKernelMeasure g K T p t
  let D := fun t x => deriv (fun r => u r x) t
  let D' := fun t x => derivWithin (fun r => u r x) (Icc s d) t
  let U := fun t x => (T - t)⁻¹ ^ 5 * u t x ^ 8
  let G := fun t x => (T - t)⁻¹ * (normGradSqFun (g t) (u t) x) ^ 2
  let q : Fin 3 → ℝ → M → ℝ := ![U, G, fun t x => D' t x ^ 2]
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hDc : ContinuousOn (Function.uncurry D') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hu.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn z hz
  have hgc := gradient_norm_sq_continuousOn_family g hmetric u hu
  have hwc : ContinuousOn (fun z : ℝ × M => (T - z.1)⁻¹) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))
  have hqc : ∀ i, ContinuousOn (Function.uncurry (q i)) (Icc s d ×ˢ univ) := by
    intro i
    fin_cases i
    · exact (hwc.pow 5).mul (hu.continuousOn.pow 8)
    · exact hwc.mul (hgc.pow 2)
    · exact hDc.pow 2
  have hq0 : ∀ i t, t ∈ Icc s d → ∀ x, 0 ≤ q i t x := by
    intro i t ht x
    have hτ := inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le))
    fin_cases i
    · exact mul_nonneg (pow_nonneg hτ 5) (by positivity)
    · exact mul_nonneg hτ (sq_nonneg _)
    · exact sq_nonneg _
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
  have hsum : (∫ t in s..d, ∫ x, ∑ i, q i t x ∂ν t) ≤ A := by
    simp only [Fin.sum_univ_three, q, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    change (∫ t in s..d, ∫ x, U t x + G t x + D' t x ^ 2 ∂ν t) ≤ A
    rw [htransfer (fun t x y => U t x + G t x + y ^ 2)]
    exact hbudget
  have h₀ := (nonnegative_moment_component_time_integrable_and_le_sum hK hg has hsd hdT hTb
    p q hqc hq0 0).2.trans hsum
  have h₁ := (nonnegative_moment_component_time_integrable_and_le_sum hK hg has hsd hdT hTb
    p q hqc hq0 1).2.trans hsum
  have h₂ := (nonnegative_moment_component_time_integrable_and_le_sum hK hg has hsd hdT hTb
    p q hqc hq0 2).2.trans hsum
  change (∫ t in s..d, ∫ x, D' t x ^ 2 ∂ν t) ≤ A at h₂
  rw [htransfer (fun _ _ y => y ^ 2)] at h₂
  exact ⟨h₀, h₁, h₂⟩

end RicciFlow.Analysis.Heat.Evolving
