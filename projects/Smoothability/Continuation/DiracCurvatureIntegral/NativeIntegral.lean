import Continuation.DiracCurvatureIntegral.MetricIntegral
import Continuation.DiracCurvatureDeRham.All
import Continuation.DiracCurvatureVolume.All
import Smoothability.Topology.TangentSpinorIntegral

/-! Intrinsic integration of the unchanged original tangent curvature form and metric. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The original tangent Spin orientation in the established top-form integration
carrier. Its pointwise orientations are unchanged. -/
def topFormOrientation :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    TauCeti.Manifold.Orientation I M (Fin 4) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact TauCeti.Manifold.Orientation.ofVectorBundleOrientation
    (Module.finBasisOfFinrankEq ℝ F s.modelRank).orientation
    (by simpa only [Fintype.card_fin] using s.modelRank.symm) s.orientation

/-- The integration orientation has exactly the original tangent fibre orientation. -/
@[simp]
theorem topFormOrientation_orientationAt (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.topFormOrientation.orientationAt x = s.orientation x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ x

/-- Forgetting the top-form integration carrier recovers the entire original
continuous tangent orientation, not only its pointwise values. -/
@[simp]
theorem topFormOrientation_toVectorBundleOrientation :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.topFormOrientation.toVectorBundleOrientation = s.orientation := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact TauCeti.Manifold.Orientation.toVectorBundleOrientation_ofVectorBundleOrientation _ _ _

/-- The intrinsic oriented integral of the original curvature trace four-form is
its unchanged principal-frame coefficient integrated against the original metric
volume. Neither raw preferred-frame smoothness nor an integral comparison is assumed. -/
theorem integralTopForm_tangentCurvatureTraceFourForm
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    TauCeti.integralTopForm s.topFormOrientation (fun x => s.tangentCurvatureTraceFourForm x) =
      ∫ p,
        let e := (s.frameProjection
          (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
        s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) ∂s.metricVolume := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (TangentSpace I : M → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  intro _
  rw [s.metricVolume_eq_riemannianVolume]
  apply TauCeti.integralTopForm_eq_integral_of_eq_smul_volumeForm
  · simpa only [s.tangentCurvatureTraceSmoothFourForm_toRoughForm] using
      s.tangentCurvatureTraceSmoothFourForm.isSmoothForm.integrableTopForm
        (isClosed_tsupport _).isCompact (Module.finBasisOfFinrankEq ℝ F s.modelRank)
  · intro x
    simp only [s.topFormOrientation_orientationAt]
    exact s.tangentCurvatureTraceFourForm_eq_smul_volumeForm_principal_frame x

end Smoothability.TangentSpinLift
