/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two affine backgrounds before the initial trace.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform

/-! # The endpoint forms on the resolution open

Use the same projective evaluation as in Peng Lu's target-form argument.
The center selects the potential and its projective patch. The second
point supplies the coordinates in that patch. For the initial form the
center is a point of X. For the terminal form it is its image under π.
Both identities precede the choice of a solution and its initial trace.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- On Ω the pullback along j of the form on the regular locus is the
restriction of the corresponding form on the compact resolution. Here
s and q give the centers of the potentials on V and Y respectively. -/
theorem resolution_form {M X : Scheme.{0}} (p₀ : M ⟶ X) (n : ℕ) (i : X ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space Y] [T2Space V] (Ω : TopologicalSpace.Opens Y)
    (j : Ω → V) (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (u : Y → (Sℂ ⟶ M)) (r : V → (Sℂ ⟶ X)) (hi : ∀ x : Ω, r (j x) = u x.val ≫ p₀)
    {L : Type*} (s : V → L) (q : Y → L) (hs : ∀ x : Ω, s (j x) = q x.val)
    (a : L → Fin (n + 1)) (P : ∀ g, ({l // l ≠ a g} → ℂ) → ℝ) :
    let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let m := fun y => u y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (u y)
    let z := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ev := fun y => nativeDiscPointEvaluation (r y)
    let H := fun y x => P (s y) fun l => nativeDiscPatchEval (gradeℂ n) i z ev
      (w (a (s y))) (Away.isLocalizationElem (hw (a (s y))) (hw l)) x
    let K := fun y x => P (q y) fun l => nativeDiscPatchEval (gradeℂ n) (p₀ ≫ i) m ε
      (w (a (q y))) (Away.isLocalizationElem (hw (a (q y))) (hw l)) x
    ∀ (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
      (B : DifferentialForm 𝓘(ℝ, F) V 2) (C : DifferentialForm 𝓘(ℝ, F) Y 2),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, c p p ∈ U p) → nativeDiscPointModel H B →
      nativeDiscPointBackground c U (fun p => K p ∘ (c p).symm) C →
      DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) B =
        DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C := by
  intro w hw m ε z ev H K c U B C hc hu hb hC
  have hmatch (x : Ω) : H (j x) ∘ j = K x.val ∘ (Subtype.val : Ω → Y) := by
    let R := fun (t : L) (g : Sℂ ⟶ X) => P t fun l =>
      nativeDiscPatchEval (gradeℂ n) i
        (fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ))
        (fun g => nativeDiscPointEvaluation g) (w (a t))
        (Away.isLocalizationElem (hw (a t)) (hw l)) g
    funext y
    change R (s (j x)) (r (j y)) = K x.val y.val
    rw [hs, hi]
    exact congrArg (P (q x.val)) (funext fun l =>
      (atlas_patch (gradeℂ n) p₀ i (u y.val) _
        (Away.isLocalizationElem (hw (a (q x.val))) (hw l))).symm)
  exact native_disc_marking_pointtargetform Ω j hj c U H K B C hc hu hb hC hmatch

end MMPCheck
end
