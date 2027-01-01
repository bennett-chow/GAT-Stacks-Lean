import Continuation.KirbySiebenmannRealProjectiveBundle.All

/-! The original quotient has one zero globally and the actual chart coordinate detects it. -/
noncomputable section
open Set Projectivization
open scoped LinearAlgebra.Projectivization

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F →L[ℝ] ℝ)
    (u : F) (hu : f u = 1) :
    ∃ l : affineDomain f,
      l.val.submodule.mkQ u = 0 ∧ affineCenteredHomeomorph f u hu l = 0 ∧
      ∀ k : ℙ ℝ F, k.submodule.mkQ u = 0 → k = l.val := by
  have hne : u ≠ 0 := fun h =>
    zero_ne_one (((map_zero f).symm.trans (congrArg f h.symm)).trans hu)
  let l : affineDomain f := ⟨mk ℝ u hne,
    (mk_mem_affineDomain f u hne).mpr (fun h => zero_ne_one (h.symm.trans hu))⟩
  have hz : l.val.submodule.mkQ u = 0 := (quotient_section_zero_iff u hne l.val).mpr rfl
  refine ⟨l, hz, ?_, fun k hk => (quotient_section_zero_iff u hne k).mp hk⟩
  have h := quotient_section_centered f u hu l
  rw [hz, map_zero] at h
  exact neg_eq_zero.mp h.symm
