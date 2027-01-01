/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the common resolution with the terminal labels.
-/
import LiftBiholomorphic
import LiftRange

/-! # The resolution open and the common regular labels

The point map is a continuous surjection with singleton fibers over the
chosen open. Its section identifies the full inverse image. Compatibility
of the projective atlases makes both directions holomorphic.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Set Manifold
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
local notation "IC" => 𝓘(ℂ, F)

/-- The biholomorphism onto the common labels is the actual morphism
on the whole ordinary inverse image of the chosen isomorphism open. -/
theorem resolution_labels {M Y : Scheme.{0}} [IsIntegral M] [IsIntegral Y]
    (R : M ⟶ Y) (s : Y ⟶ Sℂ) (sM : M ⟶ Sℂ) (hr : R ≫ s = sM)
    {m n : ℕ} (i : M ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = sM) (hj : j ≫ projectiveBase n = s)
    (U : Y.Opens) [Nonempty U] [IsIso (R ∣_ U)] :
    letI := ordinaryTopology sM
    letI := ordinaryTopology s
    let RC := complexPointMap sM s R hr
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ U}
    ∀ [CompactSpace (OverPoint sM)] [T2Space (OverPoint s)]
      [ChartedSpace F (OverPoint sM)] [IsManifold IC ∞ (OverPoint sM)]
      [ChartedSpace F S] [IsManifold IC ∞ S],
    nativeDiscPointCompatible m i F (fun z : OverPoint sM => z.val) →
    nativeDiscPointCompatible n j F (fun x : S => x.val.val) →
    ∃ Ω : TopologicalSpace.Opens (OverPoint sM),
      (∀ z, z ∈ Ω ↔ R (z.val (IsLocalRing.closedPoint ℂ)) ∈ U) ∧
      ∃ c : Ω ≃ₘ⟮IC, IC⟯ S, ∀ x, (c x).val = RC x.val := by
  subst sM
  let := ordinaryTopology (R ≫ s)
  let := ordinaryTopology s
  intro RC S _ _ _ _ _ _ ha hb
  obtain ⟨hc, hs⟩ := outgoing_morph R s i j hi hj ⟨U, inferInstance, inferInstance⟩
  have hu (z : S) (x y : OverPoint (R ≫ s)) (hx : RC x = z.val) (hy : RC y = z.val) :
      x = y := by
    refine Subtype.ext (open_point_unique R U x.val y.val
      (congrArg Subtype.val (hx.trans hy.symm)) ?_)
    exact show RC x ∈ S by rw [hx]; exact z.property
  obtain ⟨k, hk, he, _⟩ :=
    proper_section RC (Subtype.val : S → _) id hc hs continuous_subtype_val
      Topology.IsEmbedding.id hu (fun _ x _ => ⟨x, rfl⟩)
  obtain ⟨emb, eq⟩ := lift_range R s (R ≫ s) rfl U id Topology.IsEmbedding.id hc k hk he
  have ho : IsOpen (range k) := by
    rw [eq]
    exact (R ⁻¹ᵁ U).isOpen.preimage ha.1.1.1
  let Ω : TopologicalSpace.Opens (OverPoint (R ≫ s)) := ⟨range k, ho⟩
  obtain ⟨e, _, he'⟩ := lift_biholomorphic R U i j
    (fun z : OverPoint (R ≫ s) => z.val) (fun x : S => x.val.val)
    ha hb k ⟨emb, ho⟩ (fun x => congrArg Subtype.val (he x)) (fun x => x.property)
  exact ⟨Ω, fun z => Set.ext_iff.mp eq z, e.symm, fun x => Subtype.ext (he' x).symm⟩

end MMPCheck.Projective
end
