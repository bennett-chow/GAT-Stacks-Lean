/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapDeckDescent
import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Scalar smooth descent along the connected double cover of real projective three-space

This module uses the actual sphere in Euclidean four-space and the existing smooth
antipodal orbit quotient. The quotient projection is a smooth local diffeomorphism,
a regular covering with exactly two points in every fiber, and a map between compact
connected spaces. Its pullback identifies smooth functions on real projective
three-space with the invariant subspace for the genuine deck group. These are exactly
the even smooth functions on the three-sphere.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry Set
namespace RealProjectiveScalarDescent
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Metric.sphere (0 : V) 1
local notation "Q" => RealProjectiveSpace V
local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- The canonical antipodal quotient projection from the three-sphere to real projective space. -/
def projection : C^∞⟮𝓡 3, S; 𝓡 3, Q⟯ :=
  ⟨realProjectiveSpaceQuotientMap,
    realProjectiveSpaceQuotientMap_isLocalDiffeomorph.contMDiff⟩

/-- The actual quotient projection is a smooth local diffeomorphism. -/
theorem projection_isLocalDiffeomorph :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ projection :=
  realProjectiveSpaceQuotientMap_isLocalDiffeomorph

/-- Every projective point has a sphere representative. -/
theorem projection_surjective : Function.Surjective projection :=
  realProjectiveSpaceQuotientMap_surjective

/-- The antipodal quotient projection is a genuine topological covering map. -/
theorem projection_isCoveringMap : IsCoveringMap projection :=
  realProjectiveSpaceQuotientMap_isCoveringMap

/-- The genuine deck group acts transitively on each antipodal quotient fiber. -/
theorem projection_fiberTransitive : deck.FiberTransitive projection :=
  realProjectiveSpaceQuotientMap_isQuotientCoveringMap.deck_fiberTransitive

/-- Every projection fiber has exactly two points, so this cover is finite and nontrivial. -/
theorem projection_fiber_card (q : Q) : Nat.card (projection ⁻¹' {q}) = 2 := by
  obtain ⟨x, hx⟩ := projection_surjective q
  calc Nat.card (projection ⁻¹' {q}) = Nat.card (realProjectiveSpaceAntipodalGroup V) :=
        Nat.card_congr
          (realProjectiveSpaceQuotientMap_isQuotientCoveringMap.fiberEquivGroup ⟨x, hx⟩)
    _ = orderOf (realProjectiveSpaceAntipodalHomeomorph V).toEquiv := Nat.card_zpowers _
    _ = 2 := realProjectiveSpaceAntipodalHomeomorph_orderOf V

/-- Both the sphere and the projective quotient are compact and connected. -/
theorem compact_connected :
    (CompactSpace S ∧ ConnectedSpace S) ∧ (CompactSpace Q ∧ ConnectedSpace Q) := by
  have hs : ConnectedSpace S := Subtype.connectedSpace (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ V))
    (0 : V) zero_le_one)
  let : ConnectedSpace S := hs
  exact ⟨⟨inferInstance, hs⟩, ⟨inferInstance,
    projection_surjective.connectedSpace projection.contMDiff.continuous⟩⟩

/-- Pullback along the double cover is a continuous linear equivalence onto deck invariants. -/
def pullbackContinuousLinearEquiv :
    C^∞⟮𝓡 3, Q; ℝ⟯ ≃L[ℝ] SmoothMapTopology.deckInvariant projection :=
  SmoothMapTopology.deckPullbackContinuousLinearEquiv projection
    projection_isLocalDiffeomorph projection_surjective projection_fiberTransitive

/-- The forward equivalence is pointwise pullback along the quotient projection. -/
@[simp] theorem pullbackContinuousLinearEquiv_apply (f : C^∞⟮𝓡 3, Q; ℝ⟯) (x : S) :
    (pullbackContinuousLinearEquiv f).val x = f (projection x) := rfl

/-- The inverse equivalence takes the common value on each antipodal fiber. -/
@[simp] theorem pullbackContinuousLinearEquiv_symm_apply
    (F : SmoothMapTopology.deckInvariant projection) (x : S) :
    pullbackContinuousLinearEquiv.symm F (projection x) = F.val x :=
  SmoothMapTopology.deckPullbackContinuousLinearEquiv_symm_apply _ _ _ _ _ _


/-- Invariance under every genuine deck transformation is exactly antipodal evenness. -/
theorem mem_deckInvariant_iff_even (f : C^∞⟮𝓡 3, S; ℝ⟯) :
    f ∈ SmoothMapTopology.deckInvariant projection ↔
      ∀ x, f (realProjectiveSpaceAntipodalHomeomorph V x) = f x := by
  rw [SmoothMapTopology.deckInvariant_eq_fiberConstant projection projection_fiberTransitive]
  constructor
  · intro hf x
    apply hf
    exact realProjectiveSpaceQuotientMap_eq_iff.mpr
      (Or.inr (realProjectiveSpaceAntipodalHomeomorph_coe x))
  · intro hf x y hxy
    rcases realProjectiveSpaceQuotientMap_eq_iff.mp hxy with h | h
    · rw [h]
    · have heq : x = realProjectiveSpaceAntipodalHomeomorph V y :=
        Subtype.ext (h.trans (realProjectiveSpaceAntipodalHomeomorph_coe y).symm)
      rw [heq]
      exact hf y

/-- Every even smooth scalar function on the three-sphere descends uniquely to a smooth
function on real projective three-space. -/
theorem existsUnique_descend_of_even (f : C^∞⟮𝓡 3, S; ℝ⟯)
    (hf : ∀ x, f (realProjectiveSpaceAntipodalHomeomorph V x) = f x) :
    ∃! g : C^∞⟮𝓡 3, Q; ℝ⟯, ∀ x, g (projection x) = f x := by
  let F : SmoothMapTopology.deckInvariant projection :=
    ⟨f, (mem_deckInvariant_iff_even f).mpr hf⟩
  refine ⟨pullbackContinuousLinearEquiv.symm F, ?_, ?_⟩
  · exact pullbackContinuousLinearEquiv_symm_apply F
  · intro g hg
    ext q
    obtain ⟨x, rfl⟩ := projection_surjective q
    exact (hg x).trans (pullbackContinuousLinearEquiv_symm_apply F x).symm
end RealProjectiveScalarDescent
