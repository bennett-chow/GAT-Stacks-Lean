/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.FunctionField
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscStalkRatios

/-! # A single function field isomorphism for graph charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- The generic stalk isomorphism transports pullback on every
nonempty pair of open sets through one and the same field map. -/
def nativeDiscGraphFieldContract [IsIntegral M] [IsIntegral X] (p : M ⟶ X) : Prop :=
  ∀ W : X.Opens, Nonempty W → IsIso (p ∣_ W) →
    ∃ F : M.functionField ≃+* X.functionField,
      ∀ (U : X.Opens) [Nonempty U] (V : M.Opens) [Nonempty V] (e : V ≤ p ⁻¹ᵁ U)
        (r : Γ(X, U)), F (M.germToFunctionField V (p.appLE U V e r)) =
          X.germToFunctionField U r

variable [IsIntegral M] [IsIntegral X]

private lemma generic_transport (p : M ⟶ X) (W : X.Opens)
    [Nonempty W] [IsIso (p ∣_ W)] :
    p (genericPoint M) = genericPoint X ∧ IsIso (p.stalkMap (genericPoint M)) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨m, _⟩ := (ConcreteCategory.bijective_of_isIso (p ∣_ W).base).surjective w
  have : Nonempty (p ⁻¹ᵁ W) := ⟨m⟩
  let y := genericPoint (p ⁻¹ᵁ W)
  have hy : y.val = genericPoint M := genericPoint_eq_of_isOpenImmersion (p ⁻¹ᵁ W).ι
  rw [← hy]
  constructor
  · have h : (p ∣_ W) y = genericPoint W := genericPoint_eq_of_isOpenImmersion (p ∣_ W)
    rw [← morphismRestrict_base_coe, h]
    exact genericPoint_eq_of_isOpenImmersion W.ι
  exact (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap p W y).hom).mp inferInstance

private lemma identify_stalk (X : Scheme) [IsIntegral X] (x : X) (hx : x = genericPoint X) :
    ∃ i : X.functionField ≃+* X.presheaf.stalk x,
      ∀ (U : X.Opens) [Nonempty U] (h : x ∈ U) (r : Γ(X, U)),
        i (X.germToFunctionField U r) = X.presheaf.germ U x h r := by
  subst x
  exact ⟨RingEquiv.refl _, fun _ _ _ _ => rfl⟩

/-- Transport through the generic stalk before picking either chart.
The result commutes with restriction of the pullback to every source open. -/
theorem native_disc_graph_field (p : M ⟶ X) : nativeDiscGraphFieldContract p := by
  intro W hW hp
  obtain ⟨hx, hi⟩ := generic_transport p W
  obtain ⟨i, he⟩ := identify_stalk X _ hx
  let j := (asIso (p.stalkMap (genericPoint M))).commRingCatIsoToRingEquiv
  refine ⟨(i.trans j).symm, ?_⟩
  intro U _ V hV e r
  have hm : genericPoint M ∈ V :=
    ((genericPoint_spec M).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
  apply (i.trans j).injective
  rw [RingEquiv.apply_symm_apply, RingEquiv.trans_apply, he U (e hm)]
  change M.presheaf.germ V (genericPoint M) hm (p.appLE U V e r) =
    p.stalkMap (genericPoint M) (X.presheaf.germ U _ (e hm) r)
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, M.presheaf.germ_res_apply]
  exact (p.germ_stalkMap_apply U _ (e hm) r).symm

end DifferentialGeometry.PDE.RicciFlow
end
