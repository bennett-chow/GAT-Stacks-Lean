/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponent
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionDeckComponent

/-! # Actual degree of the connected finite coframe cover

The original component stabilizer acts simply transitively on each literal
fiber. This constructs a genuine equivalence with that finite group and
identifies the actual covering degree.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- Each actual component fiber is equivalent to the original component
stabilizer, using its proved simply transitive deck action. -/
def componentFiberEquivDeck (z₀ : (A.reductionCore K hK).TotalSpace) (q : M) :
    A.componentDeckSubgroup K hK z₀ ≃
      {z : connectedComponent z₀ // (A.reductionCore K hK).proj z = q} := by
  let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
  let x := ((A.reduction_connected_component_cover K hK z₀).2.2.2.2.1 q).choose
  have hx := ((A.reduction_connected_component_cover K hK z₀).2.2.2.2.1 q).choose_spec
  let f (a : A.componentDeckSubgroup K hK z₀) : {z : connectedComponent z₀ // p z = q} :=
    ⟨A.componentDeckHomeomorph K hK z₀ a x, hx⟩
  have hu (y : {z : connectedComponent z₀ // p z = q}) : ∃! a, f a = y := by
    obtain ⟨a, ha, huniq⟩ := A.existsUnique_componentDeck_of_projection_eq K hK
      z₀ x.1 y.1.1 x.2 y.1.2 (hx.trans y.2.symm)
    refine ⟨a, ?_, ?_⟩
    · apply Subtype.ext
      apply Subtype.ext
      exact ha
    · intro c hc
      exact huniq c (congrArg (fun z : {z : connectedComponent z₀ // p z = q} => z.1.1) hc)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    obtain ⟨c, _, hc⟩ := hu (f b)
    exact (hc a hab).trans (hc b rfl).symm
  · intro y
    obtain ⟨a, ha, _⟩ := hu y
    exact ⟨a, ha⟩

/-- The exact degree is the cardinality of the actual component-preserving
orthogonal deck subgroup. -/
theorem card_component_fiber_eq_card_deck (z₀ : (A.reductionCore K hK).TotalSpace) (q : M) :
    Nat.card {z : connectedComponent z₀ // (A.reductionCore K hK).proj z = q} =
      Nat.card (A.componentDeckSubgroup K hK z₀) :=
  (Nat.card_congr (A.componentFiberEquivDeck K hK z₀ q)).symm

end FiberBundle.SmoothCoframeAtlas
