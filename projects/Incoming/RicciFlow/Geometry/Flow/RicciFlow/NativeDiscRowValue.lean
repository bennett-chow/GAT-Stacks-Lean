/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogRatio

/-! # Evaluation of a homogeneous section on any basic chart -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Evaluate a homogeneous ratio at a point with values in ℂ,
using the given local ring morphism on the model. -/
def nativeDiscProjValue {M : Scheme.{u}} (i : M ⟶ Proj 𝒜)
    (m : M) (ε : M.presheaf.stalk m →+* ℂ)
    {f : A} (hf : f ∈ 𝒜 1) (h : i m ∈ Proj.basicOpen 𝒜 f)
    {N : ℕ} {a : A} (ha : a ∈ 𝒜 N) : ℂ :=
  ε (M.presheaf.germ (i ⁻¹ᵁ Proj.basicOpen 𝒜 f) m h
    (i.app (Proj.basicOpen 𝒜 f) (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf ha))))

/-- A homogeneous value detects the exact open and changes
by the degree power of the transition coordinate. -/
def nativeDiscRowValueContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) (m : M)
    (ε : M.presheaf.stalk m →+* ℂ) [IsLocalHom ε]
    {f : A} (hf : f ∈ 𝒜 1) (h : i m ∈ Proj.basicOpen 𝒜 f)
    {N : ℕ} {a : A} (ha : a ∈ 𝒜 N), 0 < N →
    (nativeDiscProjValue 𝒜 i m ε hf h ha ≠ 0 ↔ i m ∈ Proj.basicOpen 𝒜 a) ∧
    ∀ {g : A} (hg : g ∈ 𝒜 1) (h' : i m ∈ Proj.basicOpen 𝒜 g),
      nativeDiscProjValue 𝒜 i m ε hf h ha =
        nativeDiscProjValue 𝒜 i m ε hf h hg ^ N * nativeDiscProjValue 𝒜 i m ε hg h' ha

/-- The exact open follows by reflecting units at the given
local point. Compute the change of chart on the common germ. -/
theorem native_disc_row_value : nativeDiscRowValueContract 𝒜 := by
  intro M i m ε _ f hf h N a ha hn
  constructor
  · unfold nativeDiscProjValue
    rw [← isUnit_iff_ne_zero, isUnit_map_iff,
      ← M.mem_basicOpen _ m (show m ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 f from h),
      ← Scheme.preimage_basicOpen,
      (native_disc_global_row 𝒜 hn hf hf ha).1]
    exact ⟨fun e => e.2, fun e => ⟨h, e⟩⟩
  intro g hg h'
  have hx : i m ∈ Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g := ⟨h, h'⟩
  have he := congrArg ((Proj 𝒜).presheaf.germ _ (i m) hx)
    (native_disc_global_row 𝒜 hn hf hg ha).2
  simp only [map_mul, map_pow, (Proj 𝒜).presheaf.germ_res_apply] at he
  unfold nativeDiscProjValue
  simp only [← i.germ_stalkMap_apply, he, map_mul, map_pow]

end DifferentialGeometry.PDE.RicciFlow
end
