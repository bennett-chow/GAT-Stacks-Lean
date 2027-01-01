import IndexTheory.Index.CompletedSWSpinorBound4
import IndexTheory.Index.CompletedQuadraticResidualEstimate4
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedQuadraticBound4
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

local notation "A4" => MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "Z3" => HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
/-- The proved H4 residual estimate and the compact scalar lower bound give
uniform physical-quadratic control on every actual fixed-curvature Dirac fiber. -/
abbrev uniform_quadratic_bound_on_fixed_parameter :=
  let hscalar := SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g
  originalUniformFiber%
    (CompletedQuadraticResidualEstimate4.completed_quadratic_residual_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀
      hscalar.choose hscalar.choose_spec.2)
    dirac ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    curvature (continuous_curvatureResidualH3 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    negative ((HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).continuous)
    exterior ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb).continuous)
    zero (originalInclusionZero% (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb))

/-- Restriction to the literal original Coulomb affine coefficient slice and
physical shifted spinor, retaining the original signed curvature residual. -/
abbrev uniform_quadratic_bound_on_coulomb_fiber (β : A4) (u : P4) :=
  originalAffineFiber%
    (uniform_quadratic_bound_on_fixed_parameter C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    dirac ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    affine (curvatureResidualH3_add C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    inclusion (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm κ.1)
    base β spinor u
end IndexTheory.Index.CompletedQuadraticBound4
#lint- only unusedArguments simpNF synTaut
