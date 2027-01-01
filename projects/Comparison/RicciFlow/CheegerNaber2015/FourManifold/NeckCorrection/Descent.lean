/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Projection
import DifferentialGeometry.Topology.Diffeomorph.Restriction
import DifferentialGeometry.Topology.Manifold.Quotient

/-! Smooth descent of an equivariant ambient correction to the punctured quotient. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- The smooth diffeomorphism of the full positive quotient cylinder is induced by the
given Euclidean correction at every nonzero vector. -/
theorem exists_punctured_quotient_diffeomorph (Q : RoundSphereQuotient E 3)
    (F : E ≃ₘ⟮𝓡 4, 𝓡 4⟯ E) (h₀ : F 0 = 0)
    (heq : ∀ (A : Q.ρ.range) x, F (A.val x) = A.val (F x)) :
    ∃ f : (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × Q.Q),
      ∀ x : E, x ≠ 0 → f (roundShellCover Q x) = roundShellCover Q (F x) := by
  let := deckFintype Q
  let P := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
  let R := rayCover Q (Diffeomorph.refl (𝓡 3) Q.Q ∞)
  let π (x : puncturedFourSpace) := roundShellCover Q x.val
  have hπ : π = R ∘ P.symm := Function.extend_comp Subtype.val_injective ..
  have surj : Surjective π := hπ ▸ (rayCover_surjective Q _).comp P.symm.surjective
  have smooth : IsLocalDiffeomorph (𝓡 4) J ∞ π := by
    rw [hπ]
    intro x
    exact IsLocalDiffeomorphAt.comp J _ (P.symm.isLocalDiffeomorph x)
      (isLocalDiffeomorph_rayCover Q _ (P.symm x))
  have hne (x : E) : x ≠ 0 ↔ F x ≠ 0 := calc
    x ≠ 0 ↔ F x ≠ F 0 := F.injective.ne_iff.symm
    _ ↔ _ := by rw [h₀]
  let G := F.restrict (U := puncturedFourSpace) (V := puncturedFourSpace) hne
  have preserve {u v : puncturedFourSpace} (h : π u = π v) : π (G u) = π (G v) := by
    have h' := (roundShellCover_eq_iff_orbitProjection_eq Q u.property v.property).mp h
    obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Q.ρ.range u.val v.val
    rw [h',dist_self] at hA
    have hu := dist_eq_zero.mp hA.symm
    apply (roundShellCover_eq_iff_orbitProjection_eq Q (G u).property (G v).property).mpr
    change orbitProjection Q.ρ.range (F u.val) = orbitProjection Q.ρ.range (F v.val)
    rw [hu,heq,orbitProjection_map]
  have reflect {u v : puncturedFourSpace} (h : π (G u) = π (G v)) : π u = π v := by
    have h' := (roundShellCover_eq_iff_orbitProjection_eq Q (G u).property (G v).property).mp h
    obtain ⟨A,hA⟩ := exists_dist_orbitProjection_eq Q.ρ.range (G u).val (G v).val
    rw [h',dist_self] at hA
    have hu : F u.val = A.val (F v.val) := dist_eq_zero.mp hA.symm
    rw [← heq] at hu
    exact (roundShellCover_eq_iff_orbitProjection_eq Q u.property v.property).mpr
      ((congrArg (orbitProjection Q.ρ.range) (F.injective hu)).trans (orbitProjection_map _ A _))
  let lift (x : positiveRadius × Q.Q) := (surj x).choose
  have hl x : π (lift x) = x := (surj x).choose_spec
  let f x := π (G (lift x))
  let j x := π (G.symm (lift x))
  have hf (x : puncturedFourSpace) : f (π x) = π (G x) := preserve (hl _)
  have hj (x : puncturedFourSpace) : j (π x) = π (G.symm x) := by
    apply reflect
    rw [G.apply_symm_apply,G.apply_symm_apply,hl]
  have jf (x : positiveRadius × Q.Q) : j (f x) = x := by
    obtain ⟨y,rfl⟩ := surj x
    rw [hf,hj,G.symm_apply_apply]
  have fj (x : positiveRadius × Q.Q) : f (j x) = x := by
    obtain ⟨y,rfl⟩ := surj x
    rw [hj,hf,G.apply_symm_apply]
  have sf : ContMDiff J J ∞ f := smooth.contMDiff_of_comp_of_surjective surj
    (by rw [show f ∘ π = π ∘ G from funext hf]; exact smooth.contMDiff.comp G.contMDiff)
  have sj : ContMDiff J J ∞ j := smooth.contMDiff_of_comp_of_surjective surj
    (by rw [show j ∘ π = π ∘ G.symm from funext hj]; exact smooth.contMDiff.comp G.symm.contMDiff)
  exact ⟨⟨⟨f,j,jf,fj⟩,sf,sj⟩,fun x hx => hf ⟨x,hx⟩⟩

end DifferentialGeometry.FourManifold
