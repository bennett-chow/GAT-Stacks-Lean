/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjCover
import OriginalDiscProjBaseSources

/-! # Inverse locus of the given projective model -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On an actual projective model, the isomorphism locus of p
is the regular inverse locus of one common rational row.
All chart generation and overlap clauses are conclusions. -/
def nativeDiscProjectiveLocusContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (v : ι → A), (∀ i, v i ∈ 𝒜 1) →
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {M X : Scheme.{u}} [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of (𝒜 0))) [IsSeparated f]
      (i : M ⟶ Proj 𝒜) [IsClosedImmersion i], p ≫ f = i ≫ Proj.toSpecZero 𝒜 →
    ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∃ x : ι → X.functionField, (∃ k, x k = 1) ∧
      (∀ k, x k ≠ 0 ↔ Nonempty (i ⁻¹ᵁ Proj.basicOpen 𝒜 (v k))) ∧
      ∀ (U : X.Opens) (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] (t : U),
        letI : Nonempty U := ⟨t⟩
        nativeDiscGraphCharts p U x ∧
        (nativeDiscInverseGerm Γ(X, U) x (hU.primeIdealOf t).asIdeal ↔
          ∃ O : X.Opens, t.val ∈ O ∧ IsIso (p ∣_ O))

/-- For the given closed immersion the only projective input
is generation of the homogeneous ring in degree one. -/
theorem native_disc_projective_locus : nativeDiscProjectiveLocusContract 𝒜 := by
  intro ι _ v h hv M X _ _ p f _ i hi he W hw ho
  apply native_disc_embedded_locus p f (Proj.toSpecZero 𝒜) i he W hw ho
    (fun k => Proj.basicOpen 𝒜 (v k))
    (fun k j => Proj.awayToSection 𝒜 (v k) (Away.isLocalizationElem (h k) (h j)))
    (native_disc_proj_cover 𝒜 v h hv)
  intro k
  obtain ⟨ha, hg, _⟩ := native_disc_proj_charts 𝒜 v h hv k
  exact ⟨ha, hg⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projective_locus))

end DifferentialGeometry.PDE.RicciFlow
end
