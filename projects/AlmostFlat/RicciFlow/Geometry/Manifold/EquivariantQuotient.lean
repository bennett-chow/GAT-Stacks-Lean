/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.GroupAction.EquivariantHomeomorph
import DifferentialGeometry.Topology.Manifold.Quotient

/-! # Quotient diffeomorphisms induced by actual equivariant diffeomorphisms

The canonical orbit quotient charts and their actual local inverse projections
are used. The result preserves the original regularity, including C¹.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function Set Manifold
open scoped ContDiff
namespace Diffeomorph
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ P K}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace K X] [ChartedSpace H Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  {Γ Λ : Type*} [Group Γ] [Group Λ] [MulAction Γ X] [MulAction Λ Y]
  [ProperlyDiscontinuousSMul Γ X] [ProperlyDiscontinuousSMul Λ Y]
  [ContinuousConstSMul Γ X] [ContinuousConstSMul Λ Y]
  [IsCancelSMul Γ X] [IsCancelSMul Λ Y]
  {n : WithTop ℕ∞} [IsManifold J n X] [IsManifold I n Y]
  [ContMDiffConstSMul J n Γ X] [ContMDiffConstSMul I n Λ Y]

/-- An actual equivariant diffeomorphism descends to the canonical orbit
quotients, at exactly the same regularity and with no chosen inverse lift. -/
def orbitQuotientCongr (e : X ≃ₘ^n⟮J, I⟯ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) :
    MulAction.orbitRel.Quotient Γ X ≃ₘ^n⟮J, I⟯ MulAction.orbitRel.Quotient Λ Y := by
  let qX : X → MulAction.orbitRel.Quotient Γ X := Quotient.mk (MulAction.orbitRel Γ X)
  let qY : Y → MulAction.orbitRel.Quotient Λ Y := Quotient.mk (MulAction.orbitRel Λ Y)
  let d := e.toHomeomorph.orbitQuotientCongr ρ hρ heq
  have hqX : IsLocalDiffeomorph J J n qX :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul J
  have hqY : IsLocalDiffeomorph I I n qY :=
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul I
  have hcomm : d ∘ qX = qY ∘ e := rfl
  have hinv : d.symm ∘ qY = qX ∘ e.symm := by
    funext y
    apply d.injective
    simp only [comp_apply, d.apply_symm_apply]
    change qY y = qY (e (e.symm y))
    rw [e.apply_symm_apply]
  refine { toEquiv := d.toEquiv
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · apply hqX.contMDiff_of_comp_of_surjective (Quotient.mk_surjective)
    change ContMDiff J I n (d ∘ qX)
    rw [hcomm]
    exact hqY.contMDiff.comp e.contMDiff
  · apply hqY.contMDiff_of_comp_of_surjective (Quotient.mk_surjective)
    change ContMDiff I J n (d.symm ∘ qY)
    rw [hinv]
    exact hqX.contMDiff.comp e.symm.contMDiff

/-- The quotient diffeomorphism sends the class of x to the class of its actual
image under the original diffeomorphism. -/
theorem orbitQuotientCongr_mk (e : X ≃ₘ^n⟮J, I⟯ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) (x : X) :
    e.orbitQuotientCongr ρ hρ heq (Quotient.mk (MulAction.orbitRel Γ X) x) =
      Quotient.mk (MulAction.orbitRel Λ Y) (e x) := rfl

end Diffeomorph
