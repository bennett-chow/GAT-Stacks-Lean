import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Pi

/-! Original top exterior volume normalized on the ordered basis vector. -/

noncomputable section

/-- The top exterior power is identified with the scalar field by sending the ordered
basis top vector to one. -/
def Module.Basis.exteriorVolume {𝕜 : Type*} [Field 𝕜] {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 W) :
    (⋀[𝕜]^(Module.finrank 𝕜 W) W) ≃ₗ[𝕜] 𝕜 := by
  classical
  letI : Unique (Set.powersetCard ι (Module.finrank 𝕜 W)) :=
    { default := ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩
      uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
        simpa only [Module.finrank_eq_card_basis b] using
          (show s.val.card = Module.finrank 𝕜 W from s.prop))) }
  exact (b.exteriorPower (Module.finrank 𝕜 W)).equivFun.trans
    (LinearEquiv.funUnique _ 𝕜 𝕜)

@[simp] theorem Module.Basis.exteriorVolume_topVector
    {𝕜 : Type*} [Field 𝕜] {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 W) :
    b.exteriorVolume b.topVector = 1 := by
  classical
  simp only [Module.Basis.exteriorVolume, Module.Basis.topVector, LinearEquiv.trans_apply,
    LinearEquiv.funUnique_apply, Function.eval, Module.Basis.equivFun_self]
  exact ite_eq_left rfl

theorem Module.Basis.exteriorVolume_unique
    {𝕜 : Type*} [Field 𝕜] {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 W)
    (vol : (⋀[𝕜]^(Module.finrank 𝕜 W) W) ≃ₗ[𝕜] 𝕜)
    (hvol : vol b.topVector = 1) : vol = b.exteriorVolume := by
  apply LinearEquiv.toLinearMap_injective
  apply (b.exteriorPower (Module.finrank 𝕜 W)).ext
  intro s
  change vol (b.exteriorPower (Module.finrank 𝕜 W) s) =
    b.exteriorVolume (b.exteriorPower (Module.finrank 𝕜 W) s)
  simp only [Module.Basis.topVector_eq_exteriorPower,hvol,Module.Basis.exteriorVolume_topVector]
