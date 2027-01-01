/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCost
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionOrder

/-! # Upper regularization error for the actual stopping numerator

The error is the original scalar integral times beta and two endpoint
errors. On each fixed compact row/window it vanishes as beta tends to zero.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same actual ordinary charge differs from the unregularized
stopping numerator by at most the explicit scalar regularization error
and two initial endpoint errors. No target charge bound is assumed. -/
theorem IsSolutionOn.slicing_charge_le_stopping_cost_add_regularization_error
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    {K : KernelFunction M} {a b s d T β : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hband : Icc (-4 : ℝ) (-1 / 2) ⊆ Icc a b)
    (hsub : Icc s d ⊆ Icc (-4 : ℝ) (-1 / 2)) (hβ : 0 < β) (p : M) :
    (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge S.base.metric y β t x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
    twoCoordinateStoppingCost S.base.metric K y T p s d +
      β * ((∫ t in s..d, ∫ x, |metricScalarAt (S.base.metric t) x|
        ∂conjugateKernelMeasure S.base.metric K T p t) + 2) := by
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U1 := fun b => regularizedGradientLength g (y 0) b
  let U2 := fun b => regularizedOrderedTwoJacobian g y b
  let A := fun b t x => |metricScalarAt (g t) x| * U2 b t x
  let R := fun t x => |metricScalarAt (g t) x|
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 (b : ℝ) := regularizedGradientLength_continuousOn g (y 0) hgD (hy 0) b
  have hU2 (b : ℝ) := regularizedOrderedTwoJacobian_continuousOn g y hgD hy b
  have hRc : ContinuousOn (Function.uncurry R) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hgD.contMDiffOn).continuousOn.abs
  have hAc (b : ℝ) : ContinuousOn (Function.uncurry (A b)) (D ×ˢ univ) :=
    hRc.mul (hU2 b)
  have htime : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have hi (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (D ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (F t) (ν t) := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hF.uncurry_left t (hsub ht))).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
  have hit (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg haT hTb p htime F
      (hF.mono (prod_mono hsub Subset.rfl))).intervalIntegrable_of_Icc
        (μ := volume) hsd.le
  have hm (U : ℝ → ℝ → M → ℝ)
      (hU : ∀ b, ContinuousOn (Function.uncurry (U b)) (D ×ˢ univ))
      (herr : ∀ t x, U β t x - U 0 t x ∈ Icc (0 : ℝ) β)
      (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, U β t x ∂ν t) - (∫ x, U 0 t x ∂ν t) ∈ Icc (0 : ℝ) β := by
    have hh := kernelEvolution_sub_mem_Icc_of_sub_mem_Icc hK (htime ht).1
      (htime ht).2 hTb (continuousOn_univ.mp ((hU 0).uncurry_left t (hsub ht)))
      (continuousOn_univ.mp ((hU β).uncurry_left t (hsub ht))) (herr t) p
    rw [hK.kernelEvolution_eq_integral (htime ht).1 (htime ht).2 hTb p,
      hK.kernelEvolution_eq_integral (htime ht).1 (htime ht).2 hTb p] at hh
    exact hh
  have h1s := hm U1 hU1
    (regularizedGradientLength_sub_unregularized_mem_Icc g (y 0) hβ.le) s
    (left_mem_Icc.mpr hsd.le)
  have h1d := hm U1 hU1
    (regularizedGradientLength_sub_unregularized_mem_Icc g (y 0) hβ.le) d
    (right_mem_Icc.mpr hsd.le)
  have h2s := hm U2 hU2
    (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc g y hβ.le) s
    (left_mem_Icc.mpr hsd.le)
  have h2d := hm U2 hU2
    (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc g y hβ.le) d
    (right_mem_Icc.mpr hsd.le)
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, A β t x ∂ν t) ≤ (∫ x, A 0 t x ∂ν t) + β * ∫ x, R t x ∂ν t := by
    have hh := integral_mono (hi _ (hAc β) t ht)
      ((hi _ (hAc 0) t ht).add ((hi R hRc t ht).const_mul β)) (fun x => by
        change |metricScalarAt (g t) x| * U2 β t x ≤
          |metricScalarAt (g t) x| * U2 0 t x + β * |metricScalarAt (g t) x|
        have he := mul_le_mul_of_nonneg_left
          (regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc g y hβ.le t x).2
          (abs_nonneg (metricScalarAt (g t) x))
        dsimp only [U2]
        nlinarith only [he])
    have hadd := integral_add (hi _ (hAc 0) t ht) ((hi R hRc t ht).const_mul β)
    change (∫ x, A 0 t x + β * R t x ∂ν t) =
      (∫ x, A 0 t x ∂ν t) + (∫ x, β * R t x ∂ν t) at hadd
    change (∫ x, A β t x ∂ν t) ≤ ∫ x, A 0 t x + β * R t x ∂ν t at hh
    rw [hadd, integral_const_mul] at hh
    exact hh
  have hscalar := intervalIntegral.integral_mono_on hsd.le (hit _ (hAc β))
    ((hit _ (hAc 0)).add ((hit R hRc).const_mul β)) hpoint
  rw [intervalIntegral.integral_add (hit _ (hAc 0)) ((hit R hRc).const_mul β),
    intervalIntegral.integral_const_mul] at hscalar
  have hwin := hS.slicing_charge_window_identity y hJ hy hK hg has hsd hdT hTb
    hband hsub hβ p
  dsimp only at hwin
  change (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) =
    (∫ t in s..d, ∫ x, A β t x ∂ν t) +
    2 * (∫ t in s..d, ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
    ((∫ x, U1 β s x ∂ν s) - ∫ x, U1 β d x ∂ν d) +
    ((∫ x, U2 β s x ∂ν s) - ∫ x, U2 β d x ∂ν d) at hwin
  change (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) ≤
    (∫ t in s..d, ∫ x, A 0 t x ∂ν t) +
    2 * (∫ t in s..d, ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
      normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
    ((∫ x, U1 0 s x ∂ν s) - ∫ x, U1 0 d x ∂ν d) +
    ((∫ x, U2 0 s x ∂ν s) - ∫ x, U2 0 d x ∂ν d) +
    β * ((∫ t in s..d, ∫ x, R t x ∂ν t) + 2)
  linarith only [hwin, hscalar, h1s.2, h1d.1, h2s.2, h2d.1]
end DifferentialGeometry.PDE.RicciFlow
