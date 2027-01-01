import Continuation.KirbySiebenmannRealProjectiveBundle.Affine
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Continuous nonzero representatives near every actual real projective line. -/
noncomputable section
open Set TopologicalSpace
open scoped LinearAlgebra.Projectivization
namespace Projectivization
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A true local section of the original projection from nonzero vectors to real lines. -/
theorem exists_real_local_representative (l : ℙ ℝ F) :
    ∃ (U : Opens (ℙ ℝ F)), l ∈ U ∧
      ∃ a : C(U, {v : F // v ≠ 0}), ∀ p, mk' ℝ (a p) = p.val := by
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ l.rep (norm_ne_zero_iff.mpr l.rep_nonzero)
  let U : Opens (ℙ ℝ F) := ⟨affineDomain f, isOpen_affineDomain f⟩
  have hl : l ∈ U := by
    refine l.mk_rep ▸ (mk_mem_affineDomain f l.rep l.rep_nonzero).mpr ?_
    exact hf ▸ norm_ne_zero_iff.mpr l.rep_nonzero
  let e := affineHomeomorph f
  have hne (p : U) : (e p).val ≠ 0 := by
    intro h
    exact zero_ne_one ((map_zero f).symm.trans ((congrArg f h.symm).trans (e p).property))
  let a : C(U, {v : F // v ≠ 0}) := ⟨fun p => ⟨(e p).val, hne p⟩,
    (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  refine ⟨U, hl, a, fun p => ?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply p)

end Projectivization
