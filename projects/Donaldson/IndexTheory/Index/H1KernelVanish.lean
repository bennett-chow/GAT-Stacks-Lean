import IndexTheory.Index.S02bFromGradient
import IndexTheory.Index.ActualCoulombH1KernelCharacterization4
import Mathlib.Tactic.Linter

/-!
# H1 gradient closure is the vanishing of closed and co-closed H1 one-forms

`H1ClosedCoclosedVanish (geometry)`: every completed real H1 one-form `u` with `delta1 u = 0` and
`fullExterior1 u = 0` vanishes. For a closed simply connected manifold this is b₁ = 0 for H1
one-forms, the Hodge-theoretic content of the input.

`h1GradientClosure_iff_vanish (geometry) : H1GradientClosure ↔ H1ClosedCoclosedVanish`:
- (→) by Codex's `coulomb1_zero_iff_completed_closed_coclosed` and
  `coulomb_kernel_zero_of_smooth_gradient_closure`;
- (←) the zero one-form is the differential of the zero function (`mvfderiv_zero`), so it lies in
  the range of smooth gradients.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H1KernelVanish
open S02bFromGradient
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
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

/-- Every completed closed and co-closed real H1 one-form vanishes. -/
def H1ClosedCoclosedVanish : Prop :=
  ∀ u : MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀,
    MetricCotangentCodifferentialH1.delta1 Q σ a₀ b₀ ha₀ hb₀ u = 0 →
    FullExteriorOnOriginalH1.fullExterior1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u = 0 → u = 0

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] in
/-- The differential of the zero function is the zero one-form. -/
theorem cutoffDifferential_zero :
    Spin4.WeakLocalization4.cutoffDifferential (0 : C^∞⟮I, M; ℝ⟯).contMDiff = 0 := by
  ext x : 1
  exact mvfderiv_zero

/-- H1 gradient closure is equivalent to the vanishing of closed and co-closed H1 one-forms. -/
theorem h1GradientClosure_iff_vanish :
    H1GradientClosure C g q hm hq Q σ a₀ b₀ ha₀ hb₀ ↔
      H1ClosedCoclosedVanish C g q hm hq Q σ a₀ b₀ ha₀ hb₀ := by
  constructor
  · intro h u hδ hd
    have hu := (ActualCoulombH1KernelCharacterization4.coulomb1_zero_iff_completed_closed_coclosed
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u).mpr ⟨hδ, hd⟩
    exact ActualH1GradientClosure4.coulomb_kernel_zero_of_smooth_gradient_closure
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u hu (h u hu)
  · intro h u hu
    have hz := (ActualCoulombH1KernelCharacterization4.coulomb1_zero_iff_completed_closed_coclosed
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u).mp hu
    have h0 : u = 0 := h u hz.1 hz.2
    subst h0
    rw [map_zero]
    apply subset_closure
    refine ⟨0, ?_⟩
    beta_reduce
    rw [cutoffDifferential_zero, map_zero]

end IndexTheory.Index.H1KernelVanish
#lint- only unusedArguments simpNF checkType synTaut
