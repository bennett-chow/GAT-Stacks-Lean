import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import SpinCIndex.evidence.ProLocalFamilyGeometryConsumer

/-! Exact original diagonal normalization for the retained local family. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyGeometryConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
namespace IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

/-- The actual retained cutoff is one at every center of its open family. -/
theorem localCutoff_center (d : OriginalLocalSpinorData g hEnorm q B A i)
    (p : d.centerDomain) : d.cutoff (p, (p : M)) = 1 := by
  have h := d.cutoff_one p 0 (by simpa using d.radius_pos.le)
  simpa only [(d.center_laws p p.property).1] using h

/-- The original ambient inverse returns the zero coordinate at the diagonal. -/
theorem localInverse_center (d : OriginalLocalSpinorData g hEnorm q B A i)
    (p : d.centerDomain) : (framedBranchInverse g hEnorm q B ((p : M), (p : M))).2 = 0 := by
  have hz : (0 : Model4) ∈ Metric.ball (0 : Model4) (4 * d.radius) := by
    simpa using mul_pos (by norm_num : (0 : ℝ) < 4) d.radius_pos
  have h : framedBranchInverse g hEnorm q B (framedExponential g hEnorm q ((p : M), 0)) =
      ((p : M), 0) := localFamily_inverse_left d ⟨p.property, hz⟩
  have hc : framedExponential g hEnorm q ((p : M), 0) = ((p : M), (p : M)) :=
    Prod.ext rfl (d.center_laws p p.property).1
  rw [hc] at h
  exact congrArg Prod.snd h

#check @localCutoff_center
#print axioms localCutoff_center
#check @localInverse_center
#print axioms localInverse_center

/-- The zeroth cutoff coefficient on the diagonal is the ORIGINAL source
fiber vector in its canonical chart coframe. Neither a new scale nor a new
source identification is introduced. -/
theorem localPositiveCutoffCoefficient_zero_center
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (a : d.centerDomain → positiveSpinors) (p : d.centerDomain) :
    localPositiveCutoffCoefficient d K a 0 p p = (positiveChartCoframe C i p).symm (a p) := by
  simp only [localPositiveCutoffCoefficient, bundleHeatCoefficientInCoordinates,
    localCutoff_center d p, localInverse_center d p, (d.center_laws p p.property).2,
    Real.sqrt_one, inv_one, one_smul]
  exact (localPositiveFrame_source_identification d p (a p)).1

#check @localPositiveCutoffCoefficient_zero_center
#print axioms localPositiveCutoffCoefficient_zero_center

/-- The zeroth cutoff coefficient on the diagonal is the ORIGINAL source
fiber vector in its canonical chart coframe. Neither a new scale nor a new
source identification is introduced. -/
theorem localNegativeCutoffCoefficient_zero_center
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (a : d.centerDomain → negativeSpinors) (p : d.centerDomain) :
    localNegativeCutoffCoefficient d K a 0 p p = (negativeChartCoframe C i p).symm (a p) := by
  simp only [localNegativeCutoffCoefficient, bundleHeatCoefficientInCoordinates,
    localCutoff_center d p, localInverse_center d p, (d.center_laws p p.property).2,
    Real.sqrt_one, inv_one, one_smul]
  exact (localNegativeFrame_source_identification d p (a p)).1

#check @localNegativeCutoffCoefficient_zero_center
#print axioms localNegativeCutoffCoefficient_zero_center

end IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
