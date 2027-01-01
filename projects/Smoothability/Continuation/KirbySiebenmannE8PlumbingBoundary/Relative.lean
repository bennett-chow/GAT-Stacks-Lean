import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Sets.Opens

/-! Relative open charts on subsets matched by an ambient partial homeomorphism. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.EightPlumbing

def relativeOpen {X : Type*} [TopologicalSpace X] (s t : Set X) (h : IsOpen t) :
    Opens s := ⟨Subtype.val ⁻¹' t, h.preimage continuous_subtype_val⟩

def relativeChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} {t : Set Y} (h : e.IsImage s t) :
    relativeOpen s e.source e.open_source ≃ₜ relativeOpen t e.target e.open_target where
  toFun x := ⟨⟨e x.val.val, (h x.property).mpr x.val.property⟩, e.map_source x.property⟩
  invFun y := ⟨⟨e.symm y.val.val, (h.symm y.property).mpr y.val.property⟩,
    e.map_target y.property⟩
  left_inv x := Subtype.ext (Subtype.ext (e.left_inv x.property))
  right_inv y := Subtype.ext (Subtype.ext (e.right_inv y.property))
  continuous_toFun := ((e.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)).subtype_mk
    _).subtype_mk _
  continuous_invFun := ((e.continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)).subtype_mk
    _).subtype_mk _

end Smoothability.EightPlumbing
