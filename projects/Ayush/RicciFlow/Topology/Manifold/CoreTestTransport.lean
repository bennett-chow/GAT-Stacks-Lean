/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.Support

/-! # Actual smooth compact test transport through a retained core diffeomorphism -/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]

/-- Transport an actual compact smooth original test through the core map and
extend it by zero. The resulting function is smooth on the whole target, remains
compactly supported inside the target core, and pulls back to the original test. -/
theorem smooth_compact_core_test_transport
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    ContMDiff J 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ V ∧
      (∀ x : U, q (Φ x).val = f x.val) ∧ ∀ y ∉ V, q y = 0 := by
  classical
  let fU : U → ℝ := fun x => f x.val
  have hcU : HasCompactSupport fU := by
    have hind : _root_.Topology.IsInducing (Subtype.val : U → M) :=
      _root_.Topology.IsEmbedding.subtypeVal.isInducing
    apply HasCompactSupport.of_support_subset_isCompact (hind.isCompact_preimage' hc ?_)
    · intro x hx
      exact subset_tsupport f hx
    · exact fun x hx => ⟨⟨x, hs hx⟩, rfl⟩
  have hfU : ContMDiff I 𝓘(ℝ, ℝ) ∞ fU := hf.comp contMDiff_subtype_val
  let fV : V → ℝ := fun y => f (Φ.symm y).val
  have hcV : HasCompactSupport fV := hcU.comp_homeomorph Φ.symm.toHomeomorph
  have hfV : ContMDiff J 𝓘(ℝ, ℝ) ∞ fV := hfU.comp Φ.symm.contMDiff
  have hsV : tsupport ((Subtype.val : V → N).extend fV 0) ⊆ V :=
    (hcV.tsupport_extend_zero_subset continuous_subtype_val).trans
      (fun _ ⟨x, _, hxy⟩ => hxy ▸ x.property)
  refine ⟨hfV.extend_zero hcV, hcV.extend_zero continuous_subtype_val, hsV, ?_, ?_⟩
  · intro x
    rw [Subtype.val_injective.extend_apply]
    simp only [Φ.symm_apply_apply]
  · intro y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy (hsV h))
end RicciFlow.Topology.Manifold
