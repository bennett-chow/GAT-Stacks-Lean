/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConjugateResidualIdentity
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingChargeContinuity

/-! # Exact physical-window balance of the same common slicing charge

All within derivatives remain on the fixed original band. The identity
expresses the ordinary charge in terms of scalar cost, original Hessians,
and both endpoint means, before removing the positive regularization.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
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

/-- The same ordinary charge equals the scalar cost plus original Hessian
energy and the two prefix endpoint drops on every admitted nondegenerate
subwindow. No charge, residual or endpoint identity is a premise. -/
theorem IsSolutionOn.slicing_charge_window_identity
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
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let U1 := regularizedGradientLength g (y 0) β
    let U2 := regularizedOrderedTwoJacobian g y β
    (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) =
      (∫ t in s..d, ∫ x, |metricScalarAt (g t) x| * U2 t x ∂ν t) +
      2 * (∫ t in s..d, ∫ x,
        normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
        normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x) ∂ν t) +
      ((∫ x, U1 s x ∂ν s) - ∫ x, U1 d x ∂ν d) +
      ((∫ x, U2 s x ∂ν s) - ∫ x, U2 d x ∂ν d) := by
  dsimp only
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U1 := regularizedGradientLength g (y 0) β
  let U2 := regularizedOrderedTwoJacobian g y β
  let A := fun t x => |metricScalarAt (g t) x| * U2 t x
  let Hsum := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
    normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x)
  let R := fun U : ℝ → M → ℝ => fun t x =>
    derivWithin (fun v => U v x) D t - sliceLaplacian g t (U t) x
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 := regularizedGradientLength_contMDiffOn g (y 0) hgD (hy 0) hβ
  have hU2 := regularizedOrderedTwoJacobian_contMDiffOn g y hgD hy hβ
  have hRc (U : ℝ → M → ℝ)
      (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry U) (D ×ˢ univ)) :
      ContinuousOn (Function.uncurry (R U)) (D ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
      hgD.contMDiffOn hU).continuousOn
  have hR1c := hRc U1 hU1
  have hR2c := hRc U2 hU2
  have hAc : ContinuousOn (Function.uncurry A) (D ×ˢ univ) :=
    ((contMDiffOn_scalar_of_joint_metric_normed g hgD.contMDiffOn).continuousOn.abs.mul
      hU2.continuousOn)
  have hHc (i : Fin 2) := hessTensorAt_normSq_family_continuousOn g
    (uniqueDiffOn_Icc (by norm_num : (-4 : ℝ) < -1 / 2)) hgD.contMDiffOn
    (hS.smoothMetric.metricTensor_cont.mono (hJ.trans J.regular_subset)) (y i) (hy i)
  have hHsumc : ContinuousOn (Function.uncurry Hsum) (D ×ˢ univ) :=
    (hHc 0).add (hHc 1)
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
  have hlin : (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) =
      (∫ t in s..d, ∫ x, A t x ∂ν t) -
      (∫ t in s..d, ∫ x, R U1 t x ∂ν t) +
      2 * (∫ t in s..d, ∫ x, Hsum t x ∂ν t) -
      (∫ t in s..d, ∫ x, R U2 t x ∂ν t) := by
    calc
      _ = ∫ t in s..d, (∫ x, A t x ∂ν t) - (∫ x, R U1 t x ∂ν t) +
          2 * (∫ x, Hsum t x ∂ν t) - ∫ x, R U2 t x ∂ν t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc s d := (uIcc_of_le hsd.le ▸ ht)
        change (∫ x, A t x - R U1 t x + (2 * Hsum t x - R U2 t x) ∂ν t) = _
        have hadd := integral_add ((hi A hAc t ht').sub (hi _ hR1c t ht'))
          (((hi Hsum hHsumc t ht').const_mul 2).sub (hi _ hR2c t ht'))
        have hsub1 := integral_sub (hi A hAc t ht') (hi _ hR1c t ht')
        have hsub2 := integral_sub ((hi Hsum hHsumc t ht').const_mul 2)
          (hi _ hR2c t ht')
        simp only [Pi.sub_apply] at hadd hsub1 hsub2
        rw [hadd, hsub1, hsub2, integral_const_mul]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub
          (((hit A hAc).sub (hit _ hR1c)).add ((hit Hsum hHsumc).const_mul 2))
          (hit _ hR2c), intervalIntegral.integral_add
          ((hit A hAc).sub (hit _ hR1c)) ((hit Hsum hHsumc).const_mul 2),
          intervalIntegral.integral_sub (hit A hAc) (hit _ hR1c),
          intervalIntegral.integral_const_mul]
  have h1 := conjugate_integral_heat_residual_eq_sub hK hg has hsd hdT hTb
    (by norm_num : (-4 : ℝ) < -1 / 2) hband hsub p U1 hU1
  have h2 := conjugate_integral_heat_residual_eq_sub hK hg has hsd hdT hTb
    (by norm_num : (-4 : ℝ) < -1 / 2) hband hsub p U2 hU2
  change (∫ t in s..d, ∫ x, R U1 t x ∂ν t) = _ at h1
  change (∫ t in s..d, ∫ x, R U2 t x ∂ν t) = _ at h2
  rw [h1, h2] at hlin
  change (∫ t in s..d, ∫ x, twoCoordinateSlicingCharge g y β t x ∂ν t) =
    (∫ t in s..d, ∫ x, A t x ∂ν t) +
    2 * (∫ t in s..d, ∫ x, Hsum t x ∂ν t) +
    ((∫ x, U1 s x ∂ν s) - ∫ x, U1 d x ∂ν d) +
    ((∫ x, U2 s x ∂ν s) - ∫ x, U2 d x ∂ν d)
  linarith only [hlin]
end DifferentialGeometry.PDE.RicciFlow
