/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.OrbitIdentification
import RicciFlow.Geometry.Manifold.CompactDiffeomorphSmoothing

/-! # Identifying a smooth orbit quotient through a C1 projection

The quotient carries the smooth structure induced by the given smooth action.
A C1 local diffeomorphism with exactly its orbit fibers identifies that quotient
with its target in class C1. For compact boundaryless smooth manifolds, the
identification can then be replaced by a smooth diffeomorphism. Only the C1
identification is asserted to equal the original projection on representatives.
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

/-- A C1 projection with exactly the action orbits as fibers induces the
literal C1 identification of the existing smooth quotient with its target. -/
theorem exists_orbitQuotient_C1_diffeomorph {p : X → Y}
    (hp : IsLocalDiffeomorph I J 1 p) (hsurj : Function.Surjective p)
    (hfiber : ∀ x y : X, p x = p y ↔ x ∈ orbit Γ y) :
    ∃ e : orbitRel.Quotient Γ X ≃ₘ^1⟮I, J⟯ Y,
      ∀ x : X, e (Quotient.mk (orbitRel Γ X) x) = p x := by
  let e : orbitRel.Quotient Γ X ≃ Y :=
    (Quotient.congrRight (fun x y => (orbitRel_apply).trans (hfiber x y).symm)).trans
      (Setoid.quotientKerEquivOfSurjective p hsurj)
  have he (x : X) : e (Quotient.mk (orbitRel Γ X) x) = p x := rfl
  have hproj := isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul
    (n := 1) I (G := Γ) (M := X)
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, he⟩
  · apply hproj.contMDiff_of_comp_of_surjective Quotient.mk_surjective
    exact hp.contMDiff
  · apply hp.contMDiff_of_comp_of_surjective hsurj
    have hcomp : (e.symm ∘ p : X → orbitRel.Quotient Γ X) = Quotient.mk (orbitRel Γ X) := by
      funext x
      rw [Function.comp_apply, ← he, e.symm_apply_apply]
    rw [hcomp]
    exact hproj.contMDiff

/-- A compact smooth orbit quotient is smoothly diffeomorphic to a smooth
boundaryless target identified by a C1 local diffeomorphism with exact orbit
fibers. The smooth replacement need not equal the original projection. -/
theorem nonempty_orbitQuotient_smooth_diffeomorph_of_C1
    [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless]
    [CompactSpace (orbitRel.Quotient Γ X)] [IsManifold J ∞ Y] [T2Space Y]
    {p : X → Y} (hp : IsLocalDiffeomorph I J 1 p)
    (hsurj : Function.Surjective p)
    (hfiber : ∀ x y : X, p x = p y ↔ x ∈ orbit Γ y) :
    Nonempty (orbitRel.Quotient Γ X ≃ₘ⟮I, J⟯ Y) := by
  obtain ⟨e, _⟩ := exists_orbitQuotient_C1_diffeomorph hp hsurj hfiber
  exact e.nonempty_smooth

end MulAction
