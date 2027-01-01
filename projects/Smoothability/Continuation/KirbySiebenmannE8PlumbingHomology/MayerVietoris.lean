import Smoothability.Topology.MayerVietorisSplitting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-! The inclusion-sum in actual H₂ of any two opens with contractible intersection. -/
noncomputable section
open Set Topology TopologicalSpace DifferentialGeometry.Topology
namespace Smoothability.EightPlumbing

variable {X : Type} [TopologicalSpace X]

private def nested (A T : Set X) (h : A ⊆ T) :
    A ≃ₜ ((Subtype.val : T → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The original singular inclusion sum, into the union with its inherited topology. -/
def unionSum (U V : Opens X) : (integralSingularHomology 2 U × integralSingularHomology 2 V)
    →ₗ[ℤ] integralSingularHomology 2 ↥(U ⊔ V) :=
  intLinearMapOfAdd
    ((integralSingularHomologyMap 2
      (ContinuousMap.inclusion (show U ≤ U ⊔ V from le_sup_left))).toAddMonoidHom.coprod
      (integralSingularHomologyMap 2
        (ContinuousMap.inclusion (show V ≤ U ⊔ V from le_sup_right))).toAddMonoidHom)

theorem unionSum_bijective (U V : Opens X) [ContractibleSpace ↥(U ⊓ V)] :
    Function.Bijective (unionSum U V) := by
  let T : Set X := (U ⊔ V : Opens X)
  let A := (Subtype.val : T → X) ⁻¹' (U : Set X)
  let B := (Subtype.val : T → X) ⁻¹' (V : Set X)
  let e₁ := nested (U : Set X) T (show (U : Set X) ⊆ T from subset_union_left)
  let e₂ := nested (V : Set X) T (show (V : Set X) ⊆ T from subset_union_right)
  let e : ↥(U ⊓ V) ≃ₜ ↥(A ∩ B) :=
    nested ((U : Set X) ∩ V) T (inter_subset_left.trans subset_union_left)
  let : ContractibleSpace ↥(A ∩ B) := e.symm.contractibleSpace
  let := integralSingularHomology_subsingleton_of_contractible 1 (by decide) ↥(A ∩ B)
  let := integralSingularHomology_subsingleton_of_contractible 2 (by decide) ↥(A ∩ B)
  have hT : A ∪ B = univ := eq_univ_of_forall (fun z => z.property)
  have h := homologyCoverInclusion_bijective (U.isOpen.preimage continuous_subtype_val)
    (V.isOpen.preimage continuous_subtype_val) hT 1
  let f := integralSingularHomologyHomotopyEquiv 2 e₁.toHomotopyEquiv
  let g := integralSingularHomologyHomotopyEquiv 2 e₂.toHomotopyEquiv
  have he : (unionSum U V : _ → _) = (homologyCoverInclusion A B 2) ∘ (f.prodCongr g) := by
    funext z
    change integralSingularHomologyMap 2
        (ContinuousMap.inclusion (show U ≤ U ⊔ V from le_sup_left)) z.1 +
      integralSingularHomologyMap 2
        (ContinuousMap.inclusion (show V ≤ U ⊔ V from le_sup_right)) z.2 = _
    rw [Function.comp_apply, homologyCoverInclusion_apply]
    change _ = ((integralSingularHomologyMap 2 (ContinuousMap.subtypeVal A)).comp
      (integralSingularHomologyMap 2 (ContinuousMap.ofClass e₁))) z.1 +
      ((integralSingularHomologyMap 2 (ContinuousMap.subtypeVal B)).comp
      (integralSingularHomologyMap 2 (ContinuousMap.ofClass e₂))) z.2
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
    rfl
  rw [he]
  exact h.comp (f.prodCongr g).bijective


/-- The same original two inclusions into an explicitly identified open union. -/
theorem inclusion_pair_sum_bijective (U V W : Opens X) (h : U ⊔ V = W)
    [ContractibleSpace ↥(U ⊓ V)] (hU : U ≤ W) (hV : V ≤ W) :
    Function.Bijective (fun p : integralSingularHomology 2 U × integralSingularHomology 2 V =>
      integralSingularHomologyMap 2 (ContinuousMap.inclusion (show (U : Set X) ⊆ W from hU)) p.1 +
      integralSingularHomologyMap 2
        (ContinuousMap.inclusion (show (V : Set X) ⊆ W from hV)) p.2) := by
  subst W
  exact unionSum_bijective U V

end Smoothability.EightPlumbing
