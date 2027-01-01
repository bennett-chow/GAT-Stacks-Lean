/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionDeck
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! # The actual component deck subgroup and fiber transitivity

The stabilizer of an actual connected component is a subgroup of the original
finite orthogonal group. Its actual deck transformations act simply
transitively on each component fiber. This supplies the normal-cover
criterion without assuming that the full principal cover is connected.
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

/-- The subgroup of original orthogonal deck transformations preserving the
chosen actual connected component. -/
def componentDeckSubgroup (z₀ : (A.reductionCore K hK).TotalSpace) : Subgroup K :=
  (MulAction.stabilizer ((A.reductionCore K hK).TotalSpace ≃ₜ
    (A.reductionCore K hK).TotalSpace) (connectedComponent z₀)).comap
      (A.reductionDeckHom K hK)

/-- Membership means preserving the literal connected component. -/
theorem mem_componentDeckSubgroup_iff (z₀ : (A.reductionCore K hK).TotalSpace) (g : K) :
    g ∈ A.componentDeckSubgroup K hK z₀ ↔
      (A.reductionDeckHom K hK g) '' connectedComponent z₀ = connectedComponent z₀ := Iff.rfl

private theorem preserves_component {X : Type*} [TopologicalSpace X]
    (d : X ≃ₜ X) {x₀ x : X} (hx : x ∈ connectedComponent x₀)
    (hdx : d x ∈ connectedComponent x₀) :
    d '' connectedComponent x₀ = connectedComponent x₀ := by
  calc
    _ = d '' connectedComponent x := congrArg (fun C => d '' C) (connectedComponent_eq hx)
    _ = connectedComponent (d x) := by
      simpa only [Set.image_univ, d.surjective.range_eq, connectedComponentIn_univ] using
        d.image_connectedComponentIn (s := univ) (mem_univ x)
    _ = _ := (connectedComponent_eq hdx).symm

/-- Every two points in the same actual component fiber are related by a
unique element of its original orthogonal deck subgroup. -/
theorem existsUnique_componentDeck_of_projection_eq
    (z₀ x y : (A.reductionCore K hK).TotalSpace)
    (hx : x ∈ connectedComponent z₀) (hy : y ∈ connectedComponent z₀)
    (hxy : (A.reductionCore K hK).proj x = (A.reductionCore K hK).proj y) :
    ∃! g : A.componentDeckSubgroup K hK z₀, A.reductionDeckHom K hK g.1 x = y := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  change a = b at hxy
  subst b
  let g : K := (show K from v) * (show K from u)⁻¹
  have hg : A.reductionDeckHom K hK g ⟨a, u⟩ = ⟨a, v⟩ := by
    apply congrArg (TotalSpace.mk a)
    exact inv_mul_cancel_right (show K from v) (show K from u)
  have hmem : g ∈ A.componentDeckSubgroup K hK z₀ := by
    rw [A.mem_componentDeckSubgroup_iff]
    apply preserves_component (A.reductionDeckHom K hK g) hx
    rwa [hg]
  refine ⟨⟨g, hmem⟩, hg, ?_⟩
  intro k hk
  apply Subtype.ext
  have hku : (k.1 : K) * (show K from u) = (show K from v) :=
    (TotalSpace.mk_inj (F := K) (E := (A.reductionCore K hK).Fiber) (b := a)).mp hk
  have hgu : g * (show K from u) = (show K from v) :=
    (TotalSpace.mk_inj (F := K) (E := (A.reductionCore K hK).Fiber) (b := a)).mp hg
  exact mul_right_cancel (hku.trans hgu.symm)

/-- Each element restricts to an actual homeomorphism of the component. -/
def componentDeckHomeomorph (z₀ : (A.reductionCore K hK).TotalSpace)
    (g : A.componentDeckSubgroup K hK z₀) :
    connectedComponent z₀ ≃ₜ connectedComponent z₀ :=
  (A.reductionDeckHom K hK g.1).sets (by
    have hg := (A.mem_componentDeckSubgroup_iff K hK z₀ g.1).mp g.2
    simpa only [(A.reductionDeckHom K hK g.1).preimage_image] using
      congrArg (fun C => (A.reductionDeckHom K hK g.1) ⁻¹' C) hg)

end FiberBundle.SmoothCoframeAtlas
