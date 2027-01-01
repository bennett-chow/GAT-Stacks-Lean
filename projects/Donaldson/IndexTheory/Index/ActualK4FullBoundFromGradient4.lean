import IndexTheory.Index.ActualH1CoerciveFromGradient4
import IndexTheory.Index.OriginalK4ReducedBound4
import IndexTheory.Index.ActualHodgeNativeLocalization4
import IndexTheory.Index.ActualCoulombH1WeakClosure4
import IndexTheory.Index.OriginalK4DPlusKernel4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualK4FullBoundFromGradient4
open ActualH1CoerciveFromGradient4 OriginalK4ReducedBound4
open ActualHodgeNativeLocalization4 ActualCoulombH1WeakClosure4 FullExteriorOnOriginalH1 OriginalK4DPlusKernel4
open OriginalK4CoordinateMaps4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open MetricCotangentCodifferentialH1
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
private local instance : NormedSpace ℝ C6 := NormedSpace.restrictScalars ℝ ℂ C6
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



/-- Full original H1 control of each literal K4 coefficient, conditional on
the actual original-H1 geometric gradient-closure producer. The exact physical
selected d-plus output is used through the previously proved operator/norm
agreement. This neither bounds the H4 norm nor supplies reverse K4 regularity. -/
abbrev actual_original_K4_full_H1_bound_of_gradient_closure
    (hgrad : ∀ u : MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀,
      ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u=0 →
      MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u ∈
        closure (Set.range (fun f : C^∞⟮I,M;ℝ⟯ =>
          MetricCotangentL2Real.realSmoothEmbedding Q
            (Spin4.WeakLocalization4.cutoffDifferential f.contMDiff)))) :=
  originalK4RestrictBound%
    (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ => original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀ κ)
    reduction (id (α := MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀))
    operator (fun x => ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ x)
    output (original_K4_dPlus_L2 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    bound (exists_original_H1_full_bound_of_gradient_closure C g q hm hq Q σ a₀ b₀ ha₀ hb₀ hgrad)
    norm (original_K4_coulomb_norm C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.ActualK4FullBoundFromGradient4
#print axioms IndexTheory.Index.ActualK4FullBoundFromGradient4.actual_original_K4_full_H1_bound_of_gradient_closure
#lint- only unusedArguments simpNF synTaut
