import SpinCIndex.evidence.ProLocalChartConsumer
import IndexTheory.SpinCIndex.ExponentialFrame
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! The retained joint family supplies the SAME native restricted chart.

Exact source/target/inverse/density laws and original-frame equations bridge
the joint recursion to the existing fixed-chart transport engine. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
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
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Connection
namespace IndexTheory.SpinCIndex.ProLocalNormalChartConsumer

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

/-- The SAME retained branch contains its zero vector. -/
theorem localFamilyChart_branch_zero
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :
    (0 : Model4) ∈ (B.fixed p).hom.source := by
  have h : (0 : Model4) ∈ (framedSlice g hEnorm q B p).source :=
    (localFamilyChart_center d p).2.1
  rw [framedSlice, exponentialChartInFrame_source] at h
  simpa only [mem_preimage, map_zero] using h

/-- The retained chart differentiates to the supplied original tangent frame. -/
theorem localFamilyChart_vectorField_center
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (v : Model4) :
    HEq (coordinateVectorField (localFamilyChart d p) v (localFamilyChart d p 0))
      (((q p).toContinuousLinearEquiv g).symm v) :=
  exponentialChartInFrame_vectorField_center (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm (localFamilyChart_branch_zero d p) v

/-- The SAME chart differential, including its actual tangent-model transport. -/
theorem localFamilyChart_mfderiv_zero
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (v : Model4) :
    HEq (mfderiv 𝓘(ℝ, Model4) I (localFamilyChart d p) 0
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) 0).symm v))
      (((q p).toContinuousLinearEquiv g).symm v) :=
  exponentialChartInFrame_mfderiv_zero (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm (localFamilyChart_branch_zero d p) v

/-- The SAME retained normal chart has the prescribed orthonormal center. -/
theorem localFamilyChart_inner_center
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (v w : Model4) :
    g.inner (localFamilyChart d p 0)
      (coordinateVectorField (localFamilyChart d p) v (localFamilyChart d p 0))
      (coordinateVectorField (localFamilyChart d p) w (localFamilyChart d p 0)) = inner ℝ v w := by
  exact (exponentialChartInFrame_inner_center (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm (localFamilyChart_branch_zero d p) v w).trans
    ((q p).inner_symm_continuousLinearEquiv g v w)

/-- The actual exponential coordinate fields have zero diagonal LC correction. -/
theorem localFamilyChart_leviCivita_self_zero
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) (v : Model4) :
    LeviCivita g (coordinateVectorField (localFamilyChart d p) v) (localFamilyChart d p 0)
      (coordinateVectorField (localFamilyChart d p) v (localFamilyChart d p 0)) = (0 : Model4) :=
  exponentialChartInFrame_leviCivita_self_zero (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm (localFamilyChart_branch_zero d p) v

#check @localFamilyChart_mfderiv_zero
#print axioms localFamilyChart_mfderiv_zero
#check @localFamilyChart_branch_zero
#print axioms localFamilyChart_branch_zero
#check @localFamilyChart_vectorField_center
#print axioms localFamilyChart_vectorField_center
#check @localFamilyChart_inner_center
#print axioms localFamilyChart_inner_center
#check @localFamilyChart_leviCivita_self_zero
#print axioms localFamilyChart_leviCivita_self_zero

end IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
