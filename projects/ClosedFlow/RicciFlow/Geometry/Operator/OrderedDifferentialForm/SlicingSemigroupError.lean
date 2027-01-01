/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ResidualEvolutionL1
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingChargeDomination
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingChargeContinuity

/-! # Actual prefix semigroup errors produced by the original common charge

Both original prefixes retain the fixed derivative band [-4,-1/2]. The
actual Ricci/caloric data produce their regularity and absolute-residual
domination. On every admitted subwindow the same Qβ controls the actual
heat-semigroup deviation; no semigroup-error budget is a premise.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original common charge produces both prefix semigroup-error
bounds on every physical stopping subwindow, including its closed faces. -/
theorem IsSolutionOn.regularized_prefix_semigroup_errors_le_slicing_charge
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b s c d T β : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hsc : s ≤ c) (hcd : c ≤ d)
    (hdT : d < T) (hTb : T ≤ b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (hβ : 0 < β) (p : M) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let U1 := regularizedGradientLength S.base.metric (y 0) β
    let U2 := regularizedOrderedTwoJacobian S.base.metric y β
    let errorBand := fun U : ℝ → M → ℝ =>
      ∫ t in c..d, ∫ x, |U t x - kernelEvolution S.base.metric K s (U s) t x| ∂ν t
    let C := (d - c) * ∫ t in s..d, ∫ x,
      twoCoordinateSlicingCharge S.base.metric y β t x ∂ν t
    errorBand U1 ≤ C ∧ errorBand U2 ≤ C := by
  dsimp only
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := twoCoordinateSlicingCharge g y β
  let errorBand := fun U : ℝ → M → ℝ =>
    ∫ t in c..d, ∫ x, |U t x - kernelEvolution g K s (U s) t x| ∂ν t
  let C := (d - c) * ∫ t in s..d, ∫ x, Q t x ∂ν t
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 := regularizedGradientLength_contMDiffOn g (y 0) hgD (hy 0) hβ
  have hU2 := regularizedOrderedTwoJacobian_contMDiffOn g y hgD hy hβ
  have hQc := hS.twoCoordinateSlicingCharge_continuousOn y hJ hy hβ
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT : a < T := has.trans_lt (hsd.trans hdT)
  have apply_one (U : ℝ → M → ℝ)
      (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry U) (D ×ˢ univ))
      (hdom : ∀ t ∈ D, ∀ x,
        |derivWithin (fun r => U r x) D t - sliceLaplacian g t (U t) x| ≤ Q t x) :
      errorBand U ≤ C := by
    let R := fun t x => |derivWithin (fun r => U r x) (Icc s d) t -
      sliceLaplacian g t (U t) x|
    have hUs := hU.mono (prod_mono hsub Subset.rfl)
    have hsemi := conjugate_deviation_band_le_length_mul_heat_residual hK hg
      has hsc hcd hdT hTb p U hUs
    have hmetric := hg.contMDiffOn.mono
      (prod_mono (Icc_subset_Icc has (hdT.le.trans hTb)) Subset.rfl)
    have hRc := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd)
      hmetric hUs).continuousOn.abs
    change ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) at hRc
    have hRmean := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime R hRc
    have hQloc := hQc.mono (prod_mono hsub Subset.rfl)
    change ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) at hQloc
    have hQmean := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q hQloc
    have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
        (∫ x, R t x ∂ν t) ≤ ∫ x, Q t x ∂ν t := by
      let _ : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
        (htime ht).1 (htime ht).2 hTb p
      have hiR := (continuousOn_univ.mp (hRc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
      have hiQ := (continuousOn_univ.mp (hQloc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
      apply integral_mono hiR hiQ
      intro x
      have htm : ContDiffOn ℝ ∞ (fun r => U r x) D :=
        (hU.comp (contMDiffOn_id.prodMk contMDiffOn_const)
          (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn
      have hd := (((htm.differentiableOn (by simp)) t (hsub ht)).hasDerivWithinAt.mono hsub)
        |>.derivWithin (uniqueDiffOn_Icc hsd t ht)
      dsimp only [R]
      rw [hd]
      exact hdom t (hsub ht) x
    have hmass := intervalIntegral.integral_mono_on hsd.le
      (hRmean.intervalIntegrable_of_Icc (μ := volume) hsd.le)
      (hQmean.intervalIntegrable_of_Icc (μ := volume) hsd.le) hpoint
    exact hsemi.trans (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hcd))
  change errorBand (regularizedGradientLength g (y 0) β) ≤ C ∧
    errorBand (regularizedOrderedTwoJacobian g y β) ≤ C
  have hdom (t : ℝ) (ht : t ∈ D) (x : M) :=
    hS.twoCoordinateSlicingCharge_dominates_absolute_residuals y hJ hy hheat hβ t ht x
  have hscalar (t : ℝ) (x : M) :
      0 ≤ |metricScalarAt (g t) x| * regularizedOrderedTwoJacobian g y β t x :=
    mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · apply apply_one _ hU1
    intro t ht x
    have hh := hdom t ht x
    have hzero := abs_nonneg
      (derivWithin (fun r => regularizedOrderedTwoJacobian g y β r x) D t -
        sliceLaplacian g t (regularizedOrderedTwoJacobian g y β t) x)
    change |metricScalarAt (g t) x| * regularizedOrderedTwoJacobian g y β t x +
      |derivWithin (fun r => regularizedGradientLength g (y 0) β r x) D t -
        sliceLaplacian g t (regularizedGradientLength g (y 0) β t) x| +
      |derivWithin (fun r => regularizedOrderedTwoJacobian g y β r x) D t -
        sliceLaplacian g t (regularizedOrderedTwoJacobian g y β t) x| ≤ Q t x at hh
    linarith only [hh, hscalar t x, hzero]
  · apply apply_one _ hU2
    intro t ht x
    have hh := hdom t ht x
    have hzero := abs_nonneg
      (derivWithin (fun r => regularizedGradientLength g (y 0) β r x) D t -
        sliceLaplacian g t (regularizedGradientLength g (y 0) β t) x)
    change |metricScalarAt (g t) x| * regularizedOrderedTwoJacobian g y β t x +
      |derivWithin (fun r => regularizedGradientLength g (y 0) β r x) D t -
        sliceLaplacian g t (regularizedGradientLength g (y 0) β t) x| +
      |derivWithin (fun r => regularizedOrderedTwoJacobian g y β r x) D t -
      sliceLaplacian g t (regularizedOrderedTwoJacobian g y β t) x| ≤ Q t x at hh
    linarith only [hh, hscalar t x, hzero]
end DifferentialGeometry.PDE.RicciFlow
