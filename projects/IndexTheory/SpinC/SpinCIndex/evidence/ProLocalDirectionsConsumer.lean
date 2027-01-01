import SpinCIndex.evidence.ProLocalNormalChartConsumer
import SpinCIndex.evidence.ProOrthonormalDirectionsConsumer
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
open IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
open IndexTheory.SpinCIndex.ProOrthonormalDirectionsConsumer
open Filter
namespace IndexTheory.SpinCIndex.ProLocalDirectionsConsumer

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

/-- Original orthonormal directions on a positive ball of the SAME retained
chart. Their center agrees with the SAME original tangent frame; no spinor
frame, coefficient, chart or inverse is replaced. -/
theorem localFamilyChart_orthonormalDirections
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (e : Fin (Module.finrank ℝ Model4) → Model4)
    (he : ∀ j k, inner ℝ (e j) (e k) = if j = k then 1 else 0) :
    ∃ O : Set M, IsOpen O ∧ localFamilyChart d p 0 ∈ O ∧
      ∃ Y : Fin (Module.finrank ℝ Model4) → ∀ y : M, TangentSpace I y,
        (∀ j, ContMDiffOn I (I.prod 𝓘(ℝ, Model4)) ∞ (T% (Y j)) O) ∧
        (∀ y ∈ O, ∀ j k, g.inner y (Y j y) (Y k y) = if j = k then 1 else 0) ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Model4) r ⊆ (localFamilyChart d p).source ∧
          (∀ v ∈ Metric.ball (0 : Model4) r, localFamilyChart d p v ∈ O) ∧
          (∀ j, ContDiffOn ℝ 2 (pulledTangentDirection (localFamilyChart d p) (Y j))
            (Metric.ball 0 r)) ∧
          (∀ j, pulledTangentDirection (localFamilyChart d p) (Y j) 0 =
            e j) ∧
          (∀ v ∈ Metric.ball (0 : Model4) r, ∀ j,
            mfderiv 𝓘(ℝ, Model4) I (localFamilyChart d p) v
              ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) v).symm
                (pulledTangentDirection (localFamilyChart d p) (Y j) v)) =
              Y j (localFamilyChart d p v)) ∧
          (∀ j, HEq (Y j (localFamilyChart d p 0))
            (((q p).toContinuousLinearEquiv g).symm (e j))) := by
  have hd (v : Model4) : mfderiv 𝓘(ℝ, Model4) I (localFamilyChart d p) 0
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) 0).symm v) =
      ((q (localFamilyChart d p 0)).toContinuousLinearEquiv g).symm v := by
    have hq0 := congrArg (fun x : M =>
      (((q x).toContinuousLinearEquiv g).symm v : Model4)) (localFamilyChart_center d p).1
    exact (eq_of_heq (localFamilyChart_mfderiv_zero d p v)).trans hq0.symm
  obtain ⟨O, hO, hcO, Y, hY, horth, r, hr, hsrc, him, hβ, hβ0, himage⟩ :=
    originalOrthonormalDirections_on_ball g (localFamilyChart d p) (localFamilyChart_center d p).2
      (q (localFamilyChart d p 0)) hd e he
  refine ⟨O, hO, hcO, Y, hY, horth, r, hr, hsrc, him, hβ, hβ0, himage, ?_⟩
  intro j
  have hj := himage 0 (Metric.mem_ball_self hr) j
  rw [hβ0 j] at hj
  exact (heq_of_eq hj.symm).trans (localFamilyChart_mfderiv_zero d p _)

#check @localFamilyChart_orthonormalDirections
#print axioms localFamilyChart_orthonormalDirections
end IndexTheory.SpinCIndex.ProLocalDirectionsConsumer
