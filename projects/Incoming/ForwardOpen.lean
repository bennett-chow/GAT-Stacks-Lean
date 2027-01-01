/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforward

/-! # The actual parametrization restricted to a smaller open -/

noncomputable section
open Set Manifold DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

variable {F U V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace U] [ChartedSpace F U] [TopologicalSpace V] [ChartedSpace F V]
local notation "IC" => 𝓘(ℂ, F)

/-- No density or connectedness of the smaller open is required. -/
theorem forward_open {j : U → V} (hj : nativeDiscPointForward F j)
    (D : TopologicalSpace.Opens U) :
    nativeDiscPointForward F (j ∘ (Subtype.val : D → U)) := by
  obtain ⟨hc, T, e, _, he⟩ := hj
  have jo : Topology.IsOpenEmbedding j := by
    rw [show j = (Subtype.val : T → V) ∘ e from funext fun x => (he x).symm]
    exact T.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  let i := j ∘ (Subtype.val : D → U)
  have hi : Topology.IsOpenEmbedding i := jo.comp D.isOpen.isOpenEmbedding_subtypeVal
  let W : TopologicalSpace.Opens V := ⟨range i, hi.isOpen_range⟩
  let a : D ≃ₜ W := hi.isEmbedding.toHomeomorph
  have ci : ContMDiff IC IC ∞ i := hc.comp contMDiff_subtype_val
  have ca : ContMDiff IC IC ∞ a := (ContMDiff.subtypeVal_comp_iff W a).mp ci
  have ce : ContMDiff IC IC ∞ (fun y : W => e (a.symm y).val) := by
    apply (ContMDiff.subtypeVal_comp_iff T _).mp
    have eq : (Subtype.val : T → V) ∘ (fun y : W => e (a.symm y).val) =
        (Subtype.val : W → V) := by
      funext y
      exact (he (a.symm y).val).trans (congrArg Subtype.val (a.apply_symm_apply y))
    rw [eq]
    exact contMDiff_subtype_val
  have cb : ContMDiff IC IC ∞ a.symm := by
    apply (ContMDiff.subtypeVal_comp_iff D _).mp
    simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.contMDiff.comp ce
  exact ⟨ci, W, ⟨a.toEquiv, ca, cb⟩, rfl, fun _ => rfl⟩

end MMPCheck
end
