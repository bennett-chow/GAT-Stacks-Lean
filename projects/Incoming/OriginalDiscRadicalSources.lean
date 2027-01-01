/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRadical
import OriginalDiscGlobalRowSources

/-! # Exceptional equation in the ideal of pulled inverse entries -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The given homogeneous family on the base controls the local
exceptional equation after pulling back to any affine model chart
over a standard open. Coefficients are chosen before evaluation. -/
def nativeDiscExceptionalPowerContract : Prop :=
  ∀ {M X : Scheme.{u}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜)
    {L ι : Type*} [Fintype L] [Fintype ι] {N : ℕ}, 0 < N →
    ∀ (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N),
      (∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
        ∃ r j, t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r j)) →
      ∀ (f : A) (hf : f ∈ 𝒜 1) (U : M.Opens), IsAffineOpen U →
      ∀ (h : U ≤ (p ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 f) (e : Γ(M, U)),
        (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p t ∈ O ∧ IsIso (p ∣_ O)) →
        let z := fun a : L × ι => (p ≫ i).appLE (Proj.basicOpen 𝒜 f) U h
          (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf (hg a.1 a.2)))
        ∃ (k : ℕ) (_ : 0 < k) (b : L × ι → Γ(M, U)), e ^ k = ∑ a, b a * z a

/-- The chart coordinate is arbitrary. Use the open formula
in the common degree even away from the chart of origin of a row. -/
theorem native_disc_exceptional_power : nativeDiscExceptionalPowerContract 𝒜 := by
  intro M X p i L ι _ _ N hN g hg hl f hf U hU h e he z
  apply native_disc_radical M U hU e z
  intro t ht
  obtain ⟨r, j, hj⟩ := (hl (p t)).mp (he t ht)
  refine ⟨(r, j), ?_⟩
  have hu := M.basicOpen_le _ ht
  unfold z
  rw [Scheme.basicOpen_appLE, (native_disc_global_row 𝒜 hN hf hf (hg r j)).1]
  exact ⟨hu, h hu, hj⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_exceptional_power))

end DifferentialGeometry.PDE.RicciFlow
end
