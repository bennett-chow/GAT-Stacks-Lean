/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the actual target potentials.
-/
import TargetEvaluation

/-! # The projective potential on both regular manifolds -/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow
open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

namespace MMPCheck
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- At each marked center use the same patch. This equality holds
as a function of the second variable, including the convention for
extending the coordinate ratios outside the patch. -/
theorem equal_projective_potentials {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X Y : Scheme.{0}} (π : X ⟶ Y) (j : Y ⟶ Proj 𝒜)
    {α : Type*} (v : α → A) (hv : ∀ l, v l ∈ 𝒜 1)
    (a : (Sℂ ⟶ Y) → α) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ)
    {V Z W : Type*} (r : V → (Sℂ ⟶ X)) (s : Z → (Sℂ ⟶ Y))
    (i : W → V) (k : W → Z) (he : ∀ x, s (k x) = r (i x) ≫ π) :
    let m := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (r y)
    let t := fun y => s y (IsLocalRing.closedPoint ℂ)
    let δ := fun y => nativeDiscPointEvaluation (s y)
    let H := fun x y => P (r x ≫ π) fun l => nativeDiscPatchEval 𝒜 (π ≫ j) m ε
      (v (a (r x ≫ π))) (Away.isLocalizationElem (hv (a (r x ≫ π))) (hv l)) y
    let K := fun x y => P (s x) fun l => nativeDiscPatchEval 𝒜 j t δ
      (v (a (s x))) (Away.isLocalizationElem (hv (a (s x))) (hv l)) y
    ∀ x y, H (i x) (i y) = K (k x) (k y) := by
  intro m ε t δ H K x y
  let L := fun b (l : α) (g : Sℂ ⟶ Y) =>
    nativeDiscPatchEval 𝒜 j (fun z : Sℂ ⟶ Y => z (IsLocalRing.closedPoint ℂ))
      (fun z => nativeDiscPointEvaluation z) (v b) (Away.isLocalizationElem (hv b) (hv l)) g
  change H (i x) (i y) = P (s (k x)) (fun l => L (a (s (k x))) l (s (k y)))
  rw [he x, he y]
  unfold H
  apply congrArg
  funext l
  exact atlas_patch 𝒜 π j (r (i y)) _ _

end MMPCheck
end
