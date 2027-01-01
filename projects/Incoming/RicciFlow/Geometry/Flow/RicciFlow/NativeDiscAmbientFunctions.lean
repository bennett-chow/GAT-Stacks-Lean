/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTerminalLift

/-! # Ambient functions for standard-open sections -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Realize each standard-open section as a smooth complex
function of the affine coordinates with the base slot deleted.
The coefficient evaluations only need to be constant as germs. -/
def nativeDiscAmbientFunctionsContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1), Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) (x : E) (b : β),
      nativeDiscRegularPatch 𝒜 i v hv m ε x b →
      let U := Proj.basicOpen 𝒜 (v b)
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 i m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ s : Γ(Proj 𝒜, U), ∃ F : ({l : β // l ≠ b} → ℂ) → ℂ,
        ContDiff ℂ ∞ F ∧ ∀ᶠ y in 𝓝 x, ∀ h : i (m y) ∈ U,
          F (ψ y) = ε y (M.presheaf.germ (i ⁻¹ᵁ U) (m y) h (i.app U s))

/-- Extend the generators first. The base coordinate is one,
and the other coordinates extend by the ambient projections.
Extend each scalar coefficient by its value at the center. -/
theorem native_disc_ambient_functions : nativeDiscAmbientFunctionsContract 𝒜 := by
  intro M i β _ _ v hv ha E _ _ m ε x b hp U ψ s
  obtain ⟨a, rfl⟩ :=
    (Proj.basicOpenIsoAway 𝒜 (v b) (hv b) Nat.one_pos).commRingCatIsoToRingEquiv.surjective s
  change ∃ F : ({l : β // l ≠ b} → ℂ) → ℂ,
    ContDiff ℂ ∞ F ∧ ∀ᶠ y in 𝓝 x, ∀ h : i (m y) ∈ U,
      F (ψ y) = ε y (M.presheaf.germ (i ⁻¹ᵁ U) (m y) h (i.app U
        (Proj.awayToSection 𝒜 (v b) a)))
  have hx : a ∈ Algebra.adjoin (𝒜 0)
      (Set.range fun j => Away.isLocalizationElem (hv b) (hv j)) := by
    rw [native_disc_proj_span 𝒜 v hv ha b]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem a h =>
    obtain ⟨j, rfl⟩ := h
    by_cases hj : j = b
    · subst j
      refine ⟨fun _ => 1, contDiff_const, Eventually.of_forall fun y hy => ?_⟩
      have hone : Proj.awayToSection 𝒜 (v b) (Away.isLocalizationElem (hv b) (hv b)) = 1 :=
        (native_disc_proj_cover 𝒜 v hv ha).2.1 b
      rw [hone, map_one, map_one, map_one]
    let l : {l : β // l ≠ b} := ⟨j, hj⟩
    let L : ({l : β // l ≠ b} → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj l
    refine ⟨fun z => z l, L.contDiff, ?_⟩
    exact Eventually.of_forall fun y hy => by
      change i (m y) ∈ Proj.basicOpen 𝒜 (v b) at hy
      simp only [ψ, U, nativeDiscPatchEval, dite_eq_left hy]
      rfl
  | algebraMap c =>
    let t := nativeDiscPatchEval 𝒜 i m ε (v b) (algebraMap (𝒜 0) (Away 𝒜 (v b)) c)
    refine ⟨fun _ => t x, contDiff_const, ?_⟩
    filter_upwards [hp.2.1 c] with y hy
    intro h
    change i (m y) ∈ Proj.basicOpen 𝒜 (v b) at h
    exact hy.symm.trans (by simp only [U, nativeDiscPatchEval, dite_eq_left h])
  | add a b _ _ h₁ h₂ =>
    obtain ⟨F, hF, he⟩ := h₁
    obtain ⟨G, hG, hg⟩ := h₂
    refine ⟨fun z => F z + G z, hF.add hG, ?_⟩
    filter_upwards [he, hg] with y h k
    intro hy
    rw [h hy, k hy, map_add, map_add, map_add, map_add]
  | mul a b _ _ h₁ h₂ =>
    obtain ⟨F, hF, he⟩ := h₁
    obtain ⟨G, hG, hg⟩ := h₂
    refine ⟨fun z => F z * G z, hF.mul hG, ?_⟩
    filter_upwards [he, hg] with y h k
    intro hy
    rw [h hy, k hy, map_mul, map_mul, map_mul, map_mul]

end DifferentialGeometry.PDE.RicciFlow
end
