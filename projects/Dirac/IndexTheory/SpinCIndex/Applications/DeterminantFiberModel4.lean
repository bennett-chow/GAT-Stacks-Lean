import IndexTheory.SpinCIndex.Applications.ComplexCutoffForm
import IndexTheory.SpinCIndex.Applications.DeterminantCurvatureSupport4
import IndexTheory.Tensor.PullbackConstant

/-! Exact restriction to every actual original determinant fiber. The supplied connection cancels on vertical tangent vectors, and the whole cutoff curvature form pulls back to the fixed complex-plane model. No positive integral or characteristic-class image is assumed. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantFiberModel4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantGlobalAngular4 DeterminantAngularSmooth4 DeterminantAngularCutoff4
open DeterminantCurvatureExtension4 DeterminantCurvatureSupport4 DeterminantTotalSpaceGeometry4
open DeterminantAngularParametrization4 ProSuppliedConnectionConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)

omit [IsManifold I ∞ M] in
theorem angularCovector_fiberInclusion (x : M) (z v : ℂ) (hz : z ≠ 0) :
    angularCovector A (fiberInclusion (C := C) x z)
      (mfderiv 𝓘(ℝ, ℂ) J (fiberInclusion (C := C) x) z v) =
      ComplexAngularCovector.angularCovector z v := by
  have h := angularCovector_parametrization A (C.indexAt x)
    (fiberInclusion_contMDiff (C := C) x z) (C.mem_baseSet_at x) hz
  have hc : (fun w => (C.determinantCore.localTriv (C.indexAt x)
      (fiberInclusion (C := C) x w)).2) = id := by
    funext w
    change C.determinantCore.coordChange (C.indexAt x) (C.indexAt x) x w = w
    rw [C.determinantCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x)]
  have hb : (fun w => (fiberInclusion (C := C) x w).proj) = fun _ : ℂ => x := rfl
  rw [hc, hb, mfderiv_const, fderiv_id] at h
  have hv := congrArg (fun L => L v) h
  change angularCovector A (fiberInclusion (C := C) x z)
      (mfderiv 𝓘(ℝ, ℂ) J (fiberInclusion (C := C) x) z v) =
    ComplexAngularCovector.angularCovector
      (C.determinantCore.localTriv (C.indexAt x) (fiberInclusion (C := C) x z)).2 v +
    (-1 / (2 * Real.pi)) * (A.determinantForm (C.indexAt x) x 0).im at hv
  have hcz := congrFun hc z
  simp only [id_eq] at hcz
  rw [hcz] at hv
  simpa only [map_zero, Complex.zero_im, mul_zero, add_zero] using hv

/-- Exact fiber pullback of the whole-space complementary form. -/
theorem complementaryAngularForm_fiber (x : M) :
    DifferentialForm.pullback (fiberInclusion (C := C) x) (fiberInclusion_contMDiff x)
      (complementaryAngularForm A g q RA) = ComplexCutoffForm.complementaryForm := by
  ext z v
  change (1 - fiberCutoff C (fiberInclusion (C := C) x z)) *
      angularCovector A (fiberInclusion (C := C) x z)
        (mfderiv 𝓘(ℝ, ℂ) J (fiberInclusion (C := C) x) z (v 0)) =
    (1 - ComplexCutoffForm.radialCutoff z) * ComplexAngularCovector.angularCovector z (v 0)
  have hcut : fiberCutoff C (fiberInclusion (C := C) x z) = ComplexCutoffForm.radialCutoff z := rfl
  rw [hcut]
  by_cases hz : z = 0
  · subst z
    have hc : ComplexCutoffForm.radialCutoff 0 = 1 :=
      ComplexCutoffForm.radialCutoff_eventually_one.eq_of_nhds
    rw [hc, sub_self, zero_mul, zero_mul]
  · rw [angularCovector_fiberInclusion A x z (v 0) hz]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- Every actual original fiber restriction is the same fixed complex-plane two-form. -/
theorem fiberCurvatureForm_eq_model (x : M) :
    fiberCurvatureForm A g q RA hm hq x = ComplexCutoffForm.curvatureForm := by
  change (DifferentialForm.pullbackLinearMap (fiberInclusion (C := C) x)
    (fiberInclusion_contMDiff x) 2) (_ - _) = _
  rw [map_sub]
  change DifferentialForm.pullback (fiberInclusion (C := C) x) (fiberInclusion_contMDiff x)
      (DifferentialForm.pullback (fun p : C.determinantCore.TotalSpace => p.proj)
        (projection_contMDiff C) (suppliedFirstChernForm g q hm hq A RA)) -
    DifferentialForm.pullback (fiberInclusion (C := C) x) (fiberInclusion_contMDiff x)
      (DifferentialForm.exteriorDerivative (complementaryAngularForm A g q RA)) = _
  rw [← DifferentialForm.pullback_comp, DifferentialForm.exteriorDerivative_pullback,
    complementaryAngularForm_fiber]
  change DifferentialForm.pullback (fun _ : ℂ => x) contMDiff_const
    (suppliedFirstChernForm g q hm hq A RA) -
      DifferentialForm.exteriorDerivative ComplexCutoffForm.complementaryForm = _
  rw [DifferentialForm.pullback_const, zero_sub]
  rfl

end IndexTheory.SpinCIndex.DeterminantFiberModel4
