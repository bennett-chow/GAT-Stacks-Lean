/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedRound.Parameters
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! Smooth quotient coordinates on an open buffered shell of the fixed-window limit. -/
noncomputable section
open Set Manifold TopologicalSpace Metric.SplitCone
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Y : Type*} [MetricSpace Y] {b : Y} {a c : ℝ}

namespace RoundRadialModel

/-- The actual polar map restricted to its full open shell, with the inverse defined
by its angular retraction and the original marked distance. -/
theorem exists_partial_parameters (M : RoundRadialModel b)
    (D : RadialDilation M.region (a ^ 2) (c ^ 2)) (ha : 0 < a) (ha₁ : a < 1) (hc₁ : 1 < c) :
    letI := M.region.atlas
    ∃ A : PartialDiffeomorph J (𝓡 4) (positiveRadius × M.quotient.Q) (puncturedFourBall b) ∞,
      (⇑A) = M.parameters D ∧
      A.source = (fun z => z.1.val) ⁻¹' Ioo a c ∧ A.target = (radialShell b a c : Set _) := by
  classical
  let := M.region.atlas
  let Q := M.quotient
  let G := M.shellParameters D ha ha₁ hc₁
  let j (z : radialInterval a c × Q.Q) : positiveRadius × Q.Q :=
    (⟨z.1.val,ha.trans z.1.property.1⟩,z.2)
  have hj₁ : ContMDiff J 𝓘(ℝ) ∞ (fun z => (j z).1) := by
    apply (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp
    change ContMDiff J 𝓘(ℝ) ∞ (Subtype.val ∘ (Prod.fst : radialInterval a c × Q.Q → _))
    exact contMDiff_subtype_val.comp contMDiff_fst
  have hj : ContMDiff J J ∞ j := hj₁.prodMk contMDiff_snd
  have H (z : radialInterval a c × Q.Q) : M.parameters D (j z) = (G z).val := rfl
  let S := (fun z : positiveRadius × Q.Q => z.1.val) ⁻¹' Ioo a c
  let z₀ : radialInterval a c × Q.Q := (⟨1,ha₁,hc₁⟩,Q.proj (Classical.arbitrary _))
  let inc := DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡 4)
    (radialShell b a c) ⟨G z₀⟩
  have hi : inc.target = (radialShell b a c : Set _) :=
    (radialShell b a c).openPartialHomeomorphSubtypeCoe_target ⟨G z₀⟩
  let get := j ∘ G.symm ∘ inc.symm
  have ht (x : puncturedFourBall b) (hx : x ∈ radialShell b a c) :
      inc.symm x = (⟨x,hx⟩ : radialShell b a c) := Subtype.ext (inc.right_inv (hi.symm ▸ hx))
  refine ⟨{ toFun := M.parameters D, invFun := get, source := S, target := radialShell b a c,
            map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
            open_source := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst),
            open_target := (radialShell b a c).isOpen,
            contMDiffOn_toFun := (M.smooth_parameters D).contMDiffOn,
            contMDiffOn_invFun := ?_ },rfl,rfl,rfl⟩
  · intro z hz
    exact (G ((⟨z.1.val,hz⟩ : radialInterval a c),z.2)).property
  · intro x _
    exact (G.symm (inc.symm x)).1.property
  · intro z hz
    let w : radialInterval a c × Q.Q := (⟨z.1.val,hz⟩,z.2)
    change j (G.symm (inc.symm (G w).val)) = z
    rw [ht _ (G w).property]
    change j (G.symm (G w)) = z
    rw [G.symm_apply_apply]
  · intro x hx
    change M.parameters D (j (G.symm (inc.symm x))) = x
    rw [H,G.apply_symm_apply,ht _ hx]
  · exact (hj.comp G.symm.contMDiff).comp_contMDiffOn (hi ▸ inc.contMDiffOn_invFun)

end RoundRadialModel
end DifferentialGeometry.FourManifold
