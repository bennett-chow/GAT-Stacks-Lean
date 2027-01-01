/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingSemigroupError
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostApproximation
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionDeviationStability

/-! # Both original unregularized prefix errors from one actual stopping cost

Positive regularization is removed on the fixed compact row and physical
window. No heat equation for the nonsmooth zero-Jacobian norm is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both actual zero-regularization prefixes satisfy the semigroup
error bounds from the single original scalar/Hessian/endpoint stopping
numerator, on the same source, kernel and physical window. -/
theorem IsSolutionOn.unregularized_prefix_semigroup_errors_le_stopping_cost
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b s c d T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hsc : s ≤ c) (hcd : c ≤ d)
    (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (p : M) :
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let U1 := regularizedGradientLength S.base.metric (y 0) 0
    let U2 := regularizedOrderedTwoJacobian S.base.metric y 0
    let errorBand := fun U : ℝ → M → ℝ =>
      ∫ t in c..d, ∫ x, |U t x - kernelEvolution S.base.metric K s (U s) t x| ∂ν t
    let C := (d - c) * twoCoordinateStoppingCost S.base.metric K y T p s d
    errorBand U1 ≤ C ∧ errorBand U2 ≤ C := by
  dsimp only
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U1 := fun β => regularizedGradientLength g (y 0) β
  let U2 := fun β => regularizedOrderedTwoJacobian g y β
  let errorBand := fun U : ℝ → M → ℝ =>
    ∫ t in c..d, ∫ x, |U t x - kernelEvolution g K s (U s) t x| ∂ν t
  let cost := twoCoordinateStoppingCost g K y T p s d
  let L := d - c
  let R := ∫ t in s..d, ∫ x, |metricScalarAt (g t) x| ∂ν t
  have hL : 0 ≤ L := sub_nonneg.mpr hcd
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 (β : ℝ) := regularizedGradientLength_continuousOn g (y 0) hgD (hy 0) β
  have hU2 (β : ℝ) := regularizedOrderedTwoJacobian_continuousOn g y hgD hy β
  have hpair (β : ℝ) (hβ : 0 < β) :
      errorBand (U1 β) ≤ L * (∫ t in s..d, ∫ x,
        twoCoordinateSlicingCharge g y β t x ∂ν t) ∧
      errorBand (U2 β) ≤ L * (∫ t in s..d, ∫ x,
        twoCoordinateSlicingCharge g y β t x ∂ν t) :=
    hS.regularized_prefix_semigroup_errors_le_slicing_charge y hJ hy hheat hK hg
      has hsd hsc hcd hdT hTb hsub hβ p
  have apply_one (U : ℝ → ℝ → M → ℝ)
      (hU : ∀ β, ContinuousOn (Function.uncurry (U β)) (D ×ˢ univ))
      (herr : ∀ β > 0, ∀ t ∈ Icc s d, ∀ x, U β t x - U 0 t x ∈ Icc (0 : ℝ) β)
      (hreg : ∀ β > 0, errorBand (U β) ≤ L * (∫ t in s..d, ∫ x,
        twoCoordinateSlicingCharge g y β t x ∂ν t)) :
      errorBand (U 0) ≤ L * cost := by
    have happrox (β : ℝ) (hβ : 0 < β) :
        errorBand (U 0) ≤ L * cost + β * (L * (R + 3)) := by
      have hstab := conjugate_deviation_band_le_regularized_add_error hK hg
        has hsd hsc hcd hdT hTb p (U 0) (U β)
        ((hU 0).mono (prod_mono hsub Subset.rfl))
        ((hU β).mono (prod_mono hsub Subset.rfl)) (herr β hβ)
      have hcharge := hS.slicing_charge_le_stopping_cost_add_regularization_error
        y hJ hy hK hg has hsd hdT hTb hband hsub hβ p
      have hbudget := (hreg β hβ).trans (mul_le_mul_of_nonneg_left hcharge hL)
      change errorBand (U 0) ≤ errorBand (U β) + β * L at hstab
      change errorBand (U β) ≤ L * (cost + β * (R + 2)) at hbudget
      nlinarith only [hstab, hbudget]
    have hc : Continuous (fun β : ℝ => L * cost + β * (L * (R + 3))) := by fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hh := ge_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin
      (fun β hβ => happrox β hβ))
    simpa only [zero_mul, add_zero] using hh
  change errorBand (U1 0) ≤ L * cost ∧ errorBand (U2 0) ≤ L * cost
  constructor
  · exact apply_one U1 hU1
      (fun β hβ t _ x => regularizedGradientLength_sub_unregularized_mem_Icc
        g (y 0) hβ.le t x) (fun β hβ => (hpair β hβ).1)
  · exact apply_one U2 hU2
      (fun β hβ t _ x => regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc
        g y hβ.le t x) (fun β hβ => (hpair β hβ).2)

/-- The same original stopping numerator also dominates the scalar
Jacobian cost, with no assumption on its sign or on any stopping inequality. -/
theorem IsSolutionOn.scalar_stopping_integral_le_stopping_cost
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc (-4 : ℝ) (-1 / 2) → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc (-4 : ℝ) (-1 / 2)) t)
    {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d)
    (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (p : M) :
    (∫ t in s..d, ∫ x, |metricScalarAt (S.base.metric t) x| *
      regularizedOrderedTwoJacobian S.base.metric y 0 t x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      twoCoordinateStoppingCost S.base.metric K y T p s d := by
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let A := fun t x => |metricScalarAt (g t) x| * regularizedOrderedTwoJacobian g y 0 t x
  let cost := twoCoordinateStoppingCost g K y T p s d
  let R := ∫ t in s..d, ∫ x, |metricScalarAt (g t) x| ∂ν t
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hA : ContinuousOn (Function.uncurry A) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hgD.contMDiffOn).continuousOn.abs.mul
      (regularizedOrderedTwoJacobian_continuousOn g y hgD hy 0)
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have happrox (β : ℝ) (hβ : 0 < β) :
      (∫ t in s..d, ∫ x, A t x ∂ν t) ≤ cost + β * (R + 2) := by
    let Q := twoCoordinateSlicingCharge g y β
    have hQ := hS.twoCoordinateSlicingCharge_continuousOn y hJ hy hβ
    have hAc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime A
      (hA.mono (prod_mono hsub Subset.rfl))
    have hQc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q
      (hQ.mono (prod_mono hsub Subset.rfl))
    have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
        (∫ x, A t x ∂ν t) ≤ ∫ x, Q t x ∂ν t := by
      let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
        (htime ht).1 (htime ht).2 hTb p
      have hiA : Integrable (A t) (ν t) :=
        (continuousOn_univ.mp (hA.uncurry_left t (hsub ht))).integrable_of_hasCompactSupport
          (μ := ν t) (HasCompactSupport.of_compactSpace _)
      have hiQ : Integrable (Q t) (ν t) :=
        (continuousOn_univ.mp (hQ.uncurry_left t (hsub ht))).integrable_of_hasCompactSupport
          (μ := ν t) (HasCompactSupport.of_compactSpace _)
      apply integral_mono hiA hiQ
      intro x
      have hdom := hS.twoCoordinateSlicingCharge_dominates_absolute_residuals
        y hJ hy hheat hβ t (hsub ht) x
      have hscalar := mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc
          g y hβ.le t x).1) (abs_nonneg (metricScalarAt (g t) x))
      have h1 := abs_nonneg
        (derivWithin (fun r => regularizedGradientLength g (y 0) β r x) D t -
          sliceLaplacian g t (regularizedGradientLength g (y 0) β t) x)
      have h2 := abs_nonneg (orderedTwoJacobianHeatResidual g y (-4) (-1 / 2) β t x)
      change A t x ≤ Q t x
      change |metricScalarAt (g t) x| * regularizedOrderedTwoJacobian g y β t x +
        |derivWithin (fun r => regularizedGradientLength g (y 0) β r x) D t -
          sliceLaplacian g t (regularizedGradientLength g (y 0) β t) x| +
        |orderedTwoJacobianHeatResidual g y (-4) (-1 / 2) β t x| ≤ Q t x at hdom
      dsimp only [A]
      linarith only [hdom, hscalar, h1, h2]
    have hh := intervalIntegral.integral_mono_on hsd.le
      (hAc.intervalIntegrable_of_Icc (μ := volume) hsd.le)
      (hQc.intervalIntegrable_of_Icc (μ := volume) hsd.le) hpoint
    exact hh.trans (hS.slicing_charge_le_stopping_cost_add_regularization_error
      y hJ hy hK hg has hsd hdT hTb hband hsub hβ p)
  have hc : Continuous (fun β : ℝ => cost + β * (R + 2)) := by fun_prop
  have ht := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hh := ge_of_tendsto ht (Filter.mem_of_superset self_mem_nhdsWithin
    (fun β hβ => happrox β hβ))
  simpa only [zero_mul, add_zero] using hh
end DifferentialGeometry.PDE.RicciFlow
