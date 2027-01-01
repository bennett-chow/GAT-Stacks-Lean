import IndexTheory.Index.CompletedQuadraticSmooth4
import IndexTheory.Index.QuadraticSpinorCoercivity4
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedQuadraticResidualEstimate4
open CompletedSWSpinorBound4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.QuadraticCompletedRange4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open SmoothSWSpinorCoercivity4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

/-- The genuine completed quadratic residual estimate, by full real-coefficient and
spinor smooth density with the genuine original smooth commuting squares. -/
abbrev completed_quadratic_residual_bound
    (S : ℝ) (hS : ∀ x, -S ≤ metricScalarAt g x / 4) :=
  completeOriginalResidual%
    (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀),
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    continuous
      (lowerOriginalContinuous%
        (originalContinuous% ((QuadraticCompletedCalculus4.quadratic_analysis
          (C := C) g q hm hq ρ a b ha hb).1))
        through ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
          I g ρ a b ha hb).continuous)),
      ((HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb).continuous.comp
        (originalContinuous% ((InferredJointAffine4.positive_joint_calculus
          Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1))),
      (lowerOriginalContinuous%
        (continuous_curvatureResidualH3 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
        through ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
          I g ρ a b ha hb).continuous))
    spaces
      (HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)),
      (HermitianSectionL2.l2NormedAddCommGroup (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g)),
      (HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g))
    smooth
      (CompletedQuadraticSmooth4.quadratic_smooth_L2 C g q hm hq ρ a b ha hb),
      (CompletedPositiveDiracSmooth4.positive_named_smooth_L2 C g q hm hq ρ a b ha hb
        Q σ a₀ b₀ ha₀ hb₀),
      (CompletedCurvatureSmooth4.curvatureResidualH3_smooth_L2 C g q hm hq ρ a b ha hb
        Q σ a₀ b₀ ha₀ hb₀)
    scalar (8*S^2 * (riemannianVolumeMeasure I M g).real univ)
    energy (QuadraticSpinorCoercivity4.quadratic_smooth_residual_bound g q hm hq S hS)
end IndexTheory.Index.CompletedQuadraticResidualEstimate4
#lint- only unusedArguments simpNF synTaut
