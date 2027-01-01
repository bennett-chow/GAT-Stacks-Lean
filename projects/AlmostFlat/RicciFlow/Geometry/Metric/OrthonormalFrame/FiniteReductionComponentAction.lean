/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionDeckComponent

/-! # The faithful original deck action on the connected component

The component stabilizer is represented faithfully by the actual restricted
deck homeomorphisms. This bundles the genuine multiplication and identity
laws without installing any global action instance.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology Pointwise
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F))
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

/-- The actual original deck action restricts to a genuine homeomorphism
group homomorphism on the chosen connected component. -/
def componentDeckHom (z₀ : (A.reductionCore K hK).TotalSpace) :
    A.componentDeckSubgroup K hK z₀ →*
      (connectedComponent z₀ ≃ₜ connectedComponent z₀) where
  toFun := A.componentDeckHomeomorph K hK z₀
  map_one' := by
    apply Homeomorph.ext
    intro z
    apply Subtype.ext
    change A.reductionDeckHom K hK (1 : K) z.1 = z.1
    exact congrArg (fun d : (A.reductionCore K hK).TotalSpace ≃ₜ
      (A.reductionCore K hK).TotalSpace => d z.1) (A.reductionDeckHom K hK).map_one
  map_mul' a b := by
    apply Homeomorph.ext
    intro z
    apply Subtype.ext
    change A.reductionDeckHom K hK (a.1 * b.1) z.1 =
      A.reductionDeckHom K hK a.1 (A.reductionDeckHom K hK b.1 z.1)
    exact congrArg (fun d : (A.reductionCore K hK).TotalSpace ≃ₜ
      (A.reductionCore K hK).TotalSpace => d z.1) ((A.reductionDeckHom K hK).map_mul a.1 b.1)

/-- The original component stabilizer acts faithfully on the actual cover. -/
theorem componentDeckHom_injective (z₀ : (A.reductionCore K hK).TotalSpace) :
    Function.Injective (A.componentDeckHom K hK z₀) := by
  let z : connectedComponent z₀ := ⟨z₀, mem_connectedComponent⟩
  intro a b hab
  let y := A.componentDeckHomeomorph K hK z₀ b z
  obtain ⟨c, _, hc⟩ := A.existsUnique_componentDeck_of_projection_eq K hK
    z₀ z.1 y.1 z.2 y.2 rfl
  have hact : A.reductionDeckHom K hK a.1 z.1 = y.1 :=
    congrArg (fun d : connectedComponent z₀ ≃ₜ connectedComponent z₀ => (d z).1) hab
  exact (hc a hact).trans (hc b rfl).symm

end FiberBundle.SmoothCoframeAtlas
