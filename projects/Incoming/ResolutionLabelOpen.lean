/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of each resolution with the same regular labels.
-/
import ResolutionProjection
import OrdinaryEmbedding

/-! # The same lift on either resolution

Start with a label in the open where the outgoing map and the
composite from the resolution are both isomorphisms. Its lift to the
resolution projects to exactly its prescribed regular representative.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Manifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck.Projective
attribute [local instance] MvPolynomial.gradedAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
local notation "IC" => 𝓘(ℂ, E)
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The preimage of the selected open is biholomorphic to its labels.
Both projection identities use equality of complex points. -/
theorem resolution_label_open {R X Y : Scheme.{0}} [IsIntegral R] [IsIntegral Y]
    (p : R ⟶ X) (r : X ⟶ Y)
    (sR : R ⟶ Sℂ) (sX : X ⟶ Sℂ) (s : Y ⟶ Sℂ) (hp : p ≫ sX = sR) (hr : r ≫ s = sX)
    {m n : ℕ} (i : R ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = sR) (hj : j ≫ projectiveBase n = s)
    (U : Y.Opens) [Nonempty U] [IsIso (r ∣_ U)] [IsIso ((p ≫ r) ∣_ U)] :
    letI := ordinaryTopology sR
    letI := ordinaryTopology s
    let q := complexPointMap sR sX p hp
    let rC := complexPointMap sX s r hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ U}
    ∀ [T2Space (OverPoint s)] [ChartedSpace E (OverPoint sR)]
      [IsManifold IC ∞ (OverPoint sR)] [ChartedSpace E S] [IsManifold IC ∞ S],
    nativeDiscPointCompatible m i E (fun z : OverPoint sR => z.val) →
    nativeDiscPointCompatible n j E (fun x : S => x.val.val) →
    ∀ {V : Type} (lab : V → OverPoint sX) (k : S → V), (∀ x, rC (lab (k x)) = x.val) →
    ∃ Ω : TopologicalSpace.Opens (OverPoint sR),
      (∀ z, z ∈ Ω ↔ p (z.val (IsLocalRing.closedPoint ℂ)) ∈ r ⁻¹ᵁ U) ∧
      ∃ c : Ω ≃ₘ⟮IC, IC⟯ S, (∀ x, lab (k (c x)) = q x.val) ∧
        ∀ x, rC (q x.val) = (c x).val := by
  let := ordinaryTopology sR
  let := ordinaryTopology s
  intro q rC S _ _ _ _ _ hR hS V lab k hk
  have : CompactSpace (OverPoint sR) := (ordinary_compact_embedding sR m i hi).1
  obtain ⟨Ω, hΩ, c, hc⟩ :=
    resolution_labels (p ≫ r) s sR (by rw [Category.assoc, hr, hp]) i j hi hj U hR hS
  have he := resolution_projection p r (p ≫ r) rfl s sX sR hr hp U Ω c hc lab k hk
  refine ⟨Ω, hΩ, c, he, ?_⟩
  intro x
  exact (congrArg rC (he x).symm).trans (hk (c x))

end MMPCheck.Projective
end
