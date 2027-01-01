/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinDerivativeIntegral
import RicciFlow.Analysis.Heat.Evolving.MomentComparison
import RicciFlow.Geometry.Flow.RicciFlow.HessianEnergy
import RicciFlow.Geometry.Operator.Hessian.Linearity

/-! # Small test budgets for sums and differences -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The combined small budget of either a sum or a difference is at most
twice the sum of the original budgets. The derivatives are ordinary time
derivatives, while smoothness is required only on the original closed band. -/
theorem test_small_budget_add_sub_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let B := fun w : ℝ → M → ℝ => ∫ t in s..d, ∫ x,
      (Real.sqrt (T - t))⁻¹ * |deriv (fun r => w r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (w t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t
    B (fun t x => u t x + v t x) ≤ 2 * (B u + B v) ∧
      B (fun t x => u t x - v t x) ≤ 2 * (B u + B v) := by
  dsimp only
  rcases hsd.eq_or_lt with rfl | hsd'
  · simp only [intervalIntegral.integral_same, add_zero, mul_zero, le_refl, and_self]
  let g := S.family.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let D := fun (w : ℝ → M → ℝ) t x => derivWithin (fun r => w r x) (Icc s d) t
  let Q := fun (w : ℝ → M → ℝ) t x =>
    normSq0S (g t) x 2 (hessTensorAt (g t) (w t) x)
  let F := fun (w : ℝ → M → ℝ) t x => (Real.sqrt (T - t))⁻¹ * |D w t x| + Q w t x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hc (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry (F w)) (Icc s d ×ˢ univ) := by
    have hDc : ContinuousOn (Function.uncurry (D w)) (Icc s d ×ˢ univ) :=
      (hw.derivWithin_fst (uniqueDiffOn_Icc hsd') (m := ∞) (by simp)).continuousOn
    have hQc : ContinuousOn (Function.uncurry (Q w)) (Icc s d ×ˢ univ) :=
      hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hmetric
        (hS.smoothMetric.metricTensor_cont.mono hcarrier) w hw
    have hweight : ContinuousOn (fun z : ℝ × M => (Real.sqrt (T - z.1))⁻¹)
        (Icc s d ×ˢ univ) :=
      (continuousOn_const.sub continuousOn_fst).sqrt.inv₀
        (fun z hz => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hz.1.2.trans_lt hdT))))
    exact (hweight.mul hDc.abs).add hQc
  have hslice (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (w t) :=
    contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hdiff (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      DifferentiableWithinAt ℝ (fun r => w r x) (Icc s d) t := by
    have htC : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => w r x) (Icc s d) :=
      hw.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hr => ⟨hr, mem_univ x⟩)
    exact htC.contDiffOn.differentiableOn (by simp) t ht
  have htransfer (w : ℝ → M → ℝ) :=
    intervalIntegral.integral_integral_derivWithin_Icc_eq hsd ν w
      (fun t x y => (Real.sqrt (T - t))⁻¹ * |y| + Q w t x)
  have hb (w : ℝ → M → ℝ)
      (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ))
      (hD : ∀ t ∈ Icc s d, ∀ x, |D w t x| ≤ |D u t x| + |D v t x|)
      (hQ : ∀ t ∈ Icc s d, ∀ x, Q w t x ≤ 2 * Q u t x + 2 * Q v t x) :
      (∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => w r x) t| +
        Q w t x ∂ν t) ≤ 2 *
      ((∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t| +
        Q u t x ∂ν t) +
       ∫ t in s..d, ∫ x, (Real.sqrt (T - t))⁻¹ * |deriv (fun r => v r x) t| +
        Q v t x ∂ν t) := by
    rw [← htransfer w, ← htransfer u, ← htransfer v]
    apply moving_integral_le_const_mul_add hK hg has hsd hdT hTb p
      (F w) (F u) (F v) (hc w hw) (hc u hu) (hc v hv) 2
    intro t ht x
    have hw0 : 0 ≤ (Real.sqrt (T - t))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hDb := mul_le_mul_of_nonneg_left (hD t ht x) hw0
    dsimp only [F]
    nlinarith only [hDb, hQ t ht x,
      mul_nonneg hw0 (abs_nonneg (D u t x)), mul_nonneg hw0 (abs_nonneg (D v t x))]
  constructor
  · refine hb (fun t x => u t x + v t x) (hu.add hv) ?_ ?_
    · intro t ht x
      dsimp only [D]
      rw [derivWithin_fun_add (hdiff u hu t ht x) (hdiff v hv t ht x)]
      exact abs_add_le _ _
    · intro t ht x
      exact normSq_hessTensorAt_add_le (g t) (hslice u hu t ht) (hslice v hv t ht) x
  · refine hb (fun t x => u t x - v t x) (hu.sub hv) ?_ ?_
    · intro t ht x
      dsimp only [D]
      rw [derivWithin_fun_sub (hdiff u hu t ht x) (hdiff v hv t ht x)]
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (D u t x) (-D v t x)
    · intro t ht x
      exact normSq_hessTensorAt_sub_le (g t) (hslice u hu t ht) (hslice v hv t ht) x

end DifferentialGeometry.PDE.RicciFlow
