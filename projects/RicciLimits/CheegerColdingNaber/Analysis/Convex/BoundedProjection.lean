/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.InnerProductSpace.WeakCompactBall
import Mathlib.Topology.Maps.Proper.Basic

/-! Closedness of bounded partial projections of closed convex sets. -/
noncomputable section
open Set Metric
open scoped Topology
namespace Convex
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The first-coordinate projection of a closed convex relation, with its
Hilbert-valued second coordinate restricted to a closed ball, is closed. -/
theorem isClosed_exists_mem_closedBall {C : Set (E × F)}
    (hC : Convex ℝ C) (hclosed : IsClosed C) (y : F) (r : ℝ) :
    IsClosed {x : E | ∃ z ∈ closedBall y r, (x, z) ∈ C} := by
  let K : Set (WeakSpace ℝ F) := toWeakSpace ℝ F '' closedBall y r
  have hK : IsCompact K := InnerProductSpace.isCompact_toWeakSpace_closedBall y r
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hweak : IsClosed (toWeakSpace ℝ (E × F) '' C) := by
    rw [← closure_eq_iff_isClosed, ← hC.toWeakSpace_closure ℝ, hclosed.closure_eq]
  let T : E × K → WeakSpace ℝ (E × F) := fun p =>
    toWeakSpace ℝ (E × F) (p.1, (toWeakSpace ℝ F).symm p.2.val)
  have hT : Continuous T := by
    apply WeakBilin.continuous_of_continuous_eval
    intro L
    let L₁ : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E F)
    let L₂ : F →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inr ℝ E F)
    have hsplit (a : E) (b : F) : L (a, b) = L₁ a + L₂ b := by
      change L (a, b) = L (a, 0) + L (0, b)
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    change Continuous (fun p : E × K => L (p.1, (toWeakSpace ℝ F).symm p.2.val))
    simp only [hsplit]
    have hsub : Continuous (fun p : E × K => (p.2.val : WeakSpace ℝ F)) :=
      continuous_subtype_val.comp continuous_snd
    exact (L₁.continuous.comp continuous_fst).add
      ((WeakBilin.eval_continuous (topDualPairing ℝ F).flip L₂).comp
        hsub)
  have hc := isClosedMap_fst_of_compactSpace _ (hweak.preimage hT)
  convert hc using 1
  ext x
  constructor
  · rintro ⟨z, hz, hcz⟩
    refine ⟨(x, ⟨toWeakSpace ℝ F z, ⟨z, hz, rfl⟩⟩), ?_, rfl⟩
    exact ⟨(x, z), hcz, rfl⟩
  · rintro ⟨⟨a, w⟩, hw, rfl⟩
    obtain ⟨z, hz, hzw⟩ := w.property
    obtain ⟨q, hq, heq⟩ := hw
    have hqeq : q = (a, z) := by
      apply (toWeakSpace ℝ (E × F)).injective
      simpa only [T, ← hzw, LinearEquiv.symm_apply_apply] using heq
    exact ⟨z, hz, hqeq ▸ hq⟩
end Convex
