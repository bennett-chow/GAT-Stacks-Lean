/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted verification of the regular outgoing lift.
-/
import RegularOpenFull
import OutgoingOpen

/-! # Identifying the preimage of the common open

The regular lift is a section over an isomorphism open. Its range is
therefore the entire inverse image in the regular manifold. This matters
both for distances and for transporting the Riemannian volume.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The same lift works for the whole range, including the membership
condition used by the algebraic complement argument. -/
theorem lift_range {X Y : Scheme.{0}} (r : X ⟶ Y) (s : Y ⟶ Sℂ)
    (sX : X ⟶ Sℂ) (hr : r ≫ s = sX) (G : Y.Opens) [IsIso (r ∣_ G)]
    [TopologicalSpace (OverPoint sX)] [TopologicalSpace (OverPoint s)]
    {Z : Type} [TopologicalSpace Z] (p : Z → OverPoint sX)
    (hp : Topology.IsEmbedding p) :
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ G}
    Continuous rC → ∀ (k : S → Z), Continuous k → (∀ x, rC (p (k x)) = x.val) →
    Topology.IsEmbedding k ∧
      range k = {z : Z | (p z).val (IsLocalRing.closedPoint ℂ) ∈ r ⁻¹ᵁ G} := by
  intro rC S hc k hk he
  have h : (rC ∘ p) ∘ k = (Subtype.val : S → _) := funext he
  refine ⟨Topology.IsEmbedding.of_comp hk (hc.comp hp.continuous) ?_, ?_⟩
  · rw [h]
    exact Topology.IsEmbedding.subtypeVal
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change rC (p (k x)) ∈ S
    rw [he x]
    exact x.property
  intro hz
  let x : S := ⟨rC (p z), hz⟩
  refine ⟨x, hp.injective (Subtype.ext ?_)⟩
  exact open_point_unique r G (p (k x)).val (p z).val
    (congrArg Subtype.val (he x)) (show rC (p (k x)) ∈ S by rw [he x]; exact x.property)

/-- A full open embedding carries the pullback measure onto the whole
manifold. Restriction to its range preserves any common dominating measure. -/
theorem lift_volume {S Z : Type*} [TopologicalSpace S] [TopologicalSpace Z]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Z] [BorelSpace Z]
    {k : S → Z} (hk : Topology.IsOpenEmbedding k) (μ : Measure Z)
    (hf : ∀ᵐ z ∂μ, z ∈ range k) :
    MeasurePreserving k (μ.comap k) μ ∧
      ∀ ν : Measure Z, μ ≤ ν → μ.comap k ≤ ν.comap k := by
  have he := hk.measurableEmbedding
  refine ⟨⟨he.measurable, ?_⟩, ?_⟩
  · rw [he.map_comap, Measure.restrict_eq_self_of_ae_mem hf]
  intro ν h A
  rw [he.comap_apply, he.comap_apply]
  exact h _

end MMPCheck.Projective
end
