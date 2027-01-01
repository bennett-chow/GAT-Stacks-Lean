/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.Quotient

/-! # Smooth identification of an actual orbit quotient

A surjective local diffeomorphism with exactly the given orbit fibers induces
a smooth identification of the existing quotient manifold with its target.
The identification is constrained by its value on every representative.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace MulAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [LocallyCompactSpace X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace K Y]
  {Γ : Type*} [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
  [ContMDiffConstSMul I ∞ Γ X] [ProperlyDiscontinuousSMul Γ X] [IsCancelSMul Γ X]

/-- Exact orbit fibers of a surjective local diffeomorphism identify the
actual quotient smoothly, with the original map on every representative. -/
theorem exists_orbitQuotient_diffeomorph {p : X → Y}
    (hp : IsLocalDiffeomorph I J ∞ p) (hsurj : Function.Surjective p)
    (hfiber : ∀ x y : X, p x = p y ↔ x ∈ orbit Γ y) :
    ∃ e : orbitRel.Quotient Γ X ≃ₘ⟮I, J⟯ Y,
      ∀ x : X, e (Quotient.mk (orbitRel Γ X) x) = p x := by
  let e : orbitRel.Quotient Γ X ≃ Y :=
    (Quotient.congrRight (fun x y => (orbitRel_apply).trans (hfiber x y).symm)).trans
      (Setoid.quotientKerEquivOfSurjective p hsurj)
  have he (x : X) : e (Quotient.mk (orbitRel Γ X) x) = p x := rfl
  have hproj := isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    (n := ∞) I (G := Γ) (M := X)
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, he⟩
  · apply hproj.contMDiff_of_comp_of_surjective Quotient.mk_surjective
    exact hp.contMDiff
  · apply hp.contMDiff_of_comp_of_surjective hsurj
    have hcomp : (e.symm ∘ p : X → orbitRel.Quotient Γ X) = Quotient.mk (orbitRel Γ X) := by
      funext x
      rw [Function.comp_apply, ← he, e.symm_apply_apply]
    rw [hcomp]
    exact hproj.contMDiff

end MulAction
