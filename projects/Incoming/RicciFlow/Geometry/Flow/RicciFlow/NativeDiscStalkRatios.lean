/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchemeGraph

/-! # Descent through a surjective stalk map -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- A surjective stalk map at one point recovers every coordinate
in the source chart as a fraction regular at the corresponding base prime. -/
def nativeDiscStalkRatiosContract (p : M ⟶ X) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : M.Opens) (e : V ≤ p ⁻¹ᵁ U),
    IsAffineOpen V → ∀ [IsDomain Γ(M, V)] (m : V),
      Function.Surjective (p.stalkMap m.val) → ∀ z : Γ(M, V),
        ∃ s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨p m.val, e m.property⟩).asIdeal ∧
          ∃ b : Γ(X, U), p.appLE U V e b = p.appLE U V e s * z

private lemma pull_germ (p : M ⟶ X) (U : X.Opens) (V : M.Opens)
    (e : V ≤ p ⁻¹ᵁ U) (m : V) (r : Γ(X, U)) :
    p.stalkMap m.val (X.presheaf.germ U (p m.val) (e m.property) r) =
      M.presheaf.germ V m.val m.property (p.appLE U V e r) := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply,
    M.presheaf.germ_res_apply]
  exact p.germ_stalkMap_apply U m.val (e m.property) r

/-- Descend the germ of the given section and clear the denominator
at the base prime. Injectivity into the source stalk gives an identity
in the chart ring itself. -/
theorem native_disc_stalk_ratios (p : M ⟶ X) : nativeDiscStalkRatiosContract p := by
  intro U hU V e hV _ m hs z
  let t : U := ⟨p m.val, e m.property⟩
  let := X.presheaf.algebra_section_stalk t
  let := M.presheaf.algebra_section_stalk m
  have := hU.isLocalization_stalk t
  have := hV.isLocalization_stalk m
  obtain ⟨w, hw⟩ := hs (M.presheaf.germ V m.val m.property z)
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (hU.primeIdealOf t).asIdeal.primeCompl w
  refine ⟨s, s.property, b, ?_⟩
  apply IsLocalization.injective (M.presheaf.stalk m.val)
    (hV.primeIdealOf m).asIdeal.primeCompl_le_nonZeroDivisors
  change M.presheaf.germ V m.val m.property (p.appLE U V e b) =
    M.presheaf.germ V m.val m.property (p.appLE U V e s * z)
  rw [map_mul, ← pull_germ, ← pull_germ, ← hw, mul_comm, ← map_mul]
  exact congrArg (p.stalkMap m.val) hbs.symm

end DifferentialGeometry.PDE.RicciFlow
end
