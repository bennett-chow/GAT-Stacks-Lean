/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPowerBound
import OriginalDiscRadicalSources

/-! # Power lower bound for the projective pole -/
noncomputable section
open scoped Topology
open Filter CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On the ordinary compact carrier use local evaluations of
the original sections and their volume-independent smooth weights.
No uniform exponent or coefficient bound is supplied. -/
def nativeDiscProjectiveBoundContract : Prop :=
  ∀ {M X : Scheme.{u}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜)
    {L ι : Type*} [Fintype L] [Fintype ι] {N : ℕ}, 0 < N →
    ∀ (g : L → ι → A) (hg : ∀ r j, g r j ∈ 𝒜 N),
      (∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
        ∃ r j, t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r j)) →
      ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (R q : Y → ℝ),
        (∀ y, 0 ≤ R y ∧ R y ≤ 1) → (∀ y, 0 ≤ q y) →
        (∀ c : Y, ∃ (f : A) (hf : f ∈ 𝒜 1) (U : M.Opens) (_ : IsAffineOpen U)
          (h : U ≤ (p ≫ i) ⁻¹ᵁ Proj.basicOpen 𝒜 f) (e : Γ(M, U))
          (E : Y → Γ(M, U) →+* ℂ) (u w : Y → ℝ),
          (∀ t : M, t ∈ M.basicOpen e → ∃ O : X.Opens, p t ∈ O ∧ IsIso (p ∣_ O)) ∧
          (∀ b, ContinuousAt (fun y => E y b) c) ∧ ContinuousAt u c ∧ ContinuousAt w c ∧
          let z := fun a : L × ι => (p ≫ i).appLE (Proj.basicOpen 𝒜 f) U h
            (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf (hg a.1 a.2)))
          ∀ᶠ y in 𝓝 c, 0 ≤ u y ∧ R y = u y * ‖E y e‖ ^ 2 ∧
            (∑ a, ‖E y (z a)‖ ^ 2) = w y * q y) →
        ∃ (K : ℕ) (_ : 0 < K) (δ : ℝ), 0 < δ ∧ ∀ y, δ * R y ^ K ≤ q y

/-- Apply the radical identity before evaluating its coefficients.
All local formulas use the same fixed homogeneous family. -/
theorem native_disc_projective_bound : nativeDiscProjectiveBoundContract 𝒜 := by
  intro M X p i L ι _ _ N hN g hg hl Y _ _ R q hr hq h
  apply native_disc_power_bound (ι := L × ι) R q hr hq
  intro c
  obtain ⟨f, hf, U, hU, hle, e, E, u, w, he, hE, hu, hw, hw'⟩ := h c
  let z := fun a : L × ι => (p ≫ i).appLE (Proj.basicOpen 𝒜 f) U hle
    (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf (hg a.1 a.2)))
  obtain ⟨k, hk, b, hb⟩ :=
    native_disc_exceptional_power 𝒜 p i hN g hg hl f hf U hU hle e he
  refine ⟨k, hk, fun y => E y e, fun y a => E y (z a), fun y a => E y (b a),
    u, w, fun a => hE (b a), hu, hw, ?_⟩
  filter_upwards [hw'] with y hy
  refine ⟨hy.1, hy.2.1, ?_, hy.2.2⟩
  rw [← map_pow, hb, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_mul (E y) (b a) (z a)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projective_bound))

end DifferentialGeometry.PDE.RicciFlow
end
