/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjBase
import OriginalDiscProjSpanSources

/-! # Projective sections over the actual ground scheme -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The precise relative section generation and overlap test
used by the embedded inverse-locus construction. -/
def nativeDiscProjChartsContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (v : ι → A) (h : ∀ i, v i ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ i,
      let V := Proj.basicOpen 𝒜 (v i)
      let z := fun j => Proj.awayToSection 𝒜 (v i) (Away.isLocalizationElem (h i) (h j))
      let S := Spec (CommRingCat.of (𝒜 0))
      IsAffineOpen V ∧
        (letI := ((Proj.toSpecZero 𝒜).appLE ⊤ V (by simp)).hom.toAlgebra
         Algebra.adjoin Γ(S, ⊤) (Set.range z) = ⊤) ∧
        ∀ j, (Proj 𝒜).basicOpen (z j) = V ⊓ Proj.basicOpen 𝒜 (v j)

/-- Generation over the actual ground-scheme sections and
the precise principal opens of the same family of generators. -/
theorem native_disc_proj_charts : nativeDiscProjChartsContract 𝒜 := by
  intro ι _ v h hv i V z S
  obtain ⟨ha, hs⟩ := native_disc_proj_sections 𝒜 v h hv i
  obtain ⟨he, ho⟩ := native_disc_proj_base 𝒜 (v i) (h i)
  refine ⟨ha, ?_, fun j => ho (v j) (h j)⟩
  let := ((Proj.toSpecZero 𝒜).appLE ⊤ V (by simp)).hom.toAlgebra
  let R := Algebra.adjoin Γ(S, ⊤) (Set.range z)
  apply top_unique
  intro y _
  refine hs R.toSubring ?_ ?_ y
  · intro r
    change (CommRingCat.ofHom (algebraMap (𝒜 0) (Away 𝒜 (v i))) ≫
      Proj.awayToSection 𝒜 (v i)) r ∈ R
    rw [← he]
    exact R.algebraMap_mem ((Scheme.ΓSpecIso (CommRingCat.of (𝒜 0))).inv r)
  · intro j
    exact Algebra.subset_adjoin ⟨j, rfl⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_proj_charts))

end DifferentialGeometry.PDE.RicciFlow
end
