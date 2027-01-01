/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedInputs

/-! # The rational determinant under change of model

An isomorphism of fields is a localization at the trivial submonoid.
This gives the differentials of the new field with their transported
basis and exact coordinates.
-/

noncomputable section
open AlgebraicGeometry
namespace MMPCheck.Projective

/-- The rational minors agree for every tuple, including dependent tuples. -/
theorem frame_pullback : FramePullback := by
  intro K L _ _ _ _ e hc n Q
  let : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  have : IsLocalization (⊥ : Submonoid K) L :=
    IsLocalization.of_le_isUnit_of_bijective (by
      rintro _ ⟨a, ha, rfl⟩
      rw [Submonoid.mem_bot.mp ha, map_one]
      exact (IsUnit.submonoid L).one_mem) e.bijective
  let g := KaehlerDifferential.map ℂ ℂ K L
  let B := Q.ofIsLocalizedModule L ⊥ g
  refine ⟨B, ?_⟩
  intro u
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingEquiv.map_det]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply]
  have h := Q.ofIsLocalizedModule_repr_apply L ⊥ g (KaehlerDifferential.D ℂ K (u j)) i
  simp only [g, KaehlerDifferential.map_D] at h
  exact h

/-- No discrepancy or principal correction occurs when the rational
frame is the transported one. -/
theorem PulledFrame.order {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [Algebra ℂ X.functionField] {K : Type*} [Field K] [Algebra ℂ K]
    {e : K ≃+* X.functionField} {n : ℕ}
    {Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)}
    {B : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField)}
    (h : PulledFrame e Q B) :
    frameOrder (M := X) (RingEquiv.refl _) B = frameOrder e Q := by
  funext x
  unfold frameOrder
  congr 1
  funext u
  have t := h fun i => e.symm (algebraMap (X.presheaf.stalk x) X.functionField (u i))
  simp only [RingEquiv.apply_symm_apply] at t
  exact t

end MMPCheck.Projective
end
