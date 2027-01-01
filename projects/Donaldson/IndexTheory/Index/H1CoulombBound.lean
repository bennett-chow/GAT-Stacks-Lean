import IndexTheory.Index.H1VanishFromHodge
import IndexTheory.Index.ActualH1CoerciveFromGradient4
import Mathlib.Tactic.Linter

/-!
# Consequences of H1 vanishing: gradient closure and the full H1 Coulomb bound

On a compact simply connected Riemannian 4-manifold, for every geometry:
- `h1GradientClosure`: Codex's `hgrad` premise holds (`S02bFromGradient.H1GradientClosure`), from
  `H1VanishFromHodge.h1ClosedCoclosedVanish` and `H1KernelVanish.h1GradientClosure_iff_vanish`;
- `exists_original_H1_full_bound`: the full H1 Coulomb bound `‖u‖ ≤ K ‖coulomb1 u‖` on the original
  real H1 carrier, without the kernel projection (Codex's
  `exists_original_H1_full_bound_of_gradient_closure`). This is item (b) of the S03 roadmap.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H1CoulombBound
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open OneFormPairingBridge TwoFormPairingBridge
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
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]

variable {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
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

/-- Codex's H1 gradient-closure premise holds on a compact simply connected manifold. -/
theorem h1GradientClosure [SimplyConnectedSpace M] :
    S02bFromGradient.H1GradientClosure C g q hm hq Q σ a₀ b₀ ha₀ hb₀ :=
  (H1KernelVanish.h1GradientClosure_iff_vanish C g q hm hq Q σ a₀ b₀ ha₀ hb₀).mpr
    (H1VanishFromHodge.h1ClosedCoclosedVanish C g q hm hq Q σ a₀ b₀ ha₀ hb₀)

/-- **S03(b).** The full H1 Coulomb bound on the original real H1 carrier of a compact simply
connected manifold, with no kernel projection. -/
theorem exists_original_H1_full_bound [SimplyConnectedSpace M] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀,
      ‖u‖ ≤ K * ‖ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u‖ :=
  ActualH1CoerciveFromGradient4.exists_original_H1_full_bound_of_gradient_closure
    C g q hm hq Q σ a₀ b₀ ha₀ hb₀ (h1GradientClosure C g q hm hq Q σ a₀ b₀ ha₀ hb₀)

end IndexTheory.Index.H1CoulombBound
#lint- only unusedArguments simpNF checkType synTaut
