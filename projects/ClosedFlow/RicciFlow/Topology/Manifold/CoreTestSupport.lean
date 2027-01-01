/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CoreTestTransport

/-! # Support regions of the same transported compact test -/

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

/-- A support region is retained under the same zero extension and core map.
This permits local inequalities to be transported without enlarging their ball. -/
theorem core_test_transport_support_subset
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {f : M → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ U) {S : Set M} {T : Set N}
    (hS : tsupport f ⊆ S) (hmap : ∀ x : U, x.val ∈ S → (Φ x).val ∈ T) :
    let q := (Subtype.val : V → N).extend (fun y : V => f (Φ.symm y).val) 0
    tsupport q ⊆ T := by
  dsimp only
  let fU : U → ℝ := fun x => f x.val
  have hcU : HasCompactSupport fU := by
    have hind : _root_.Topology.IsInducing (Subtype.val : U → M) :=
      _root_.Topology.IsEmbedding.subtypeVal.isInducing
    apply HasCompactSupport.of_support_subset_isCompact (hind.isCompact_preimage' hc ?_)
    · intro x hx
      exact subset_tsupport f hx
    · exact fun x hx => ⟨⟨x, hs hx⟩, rfl⟩
  let fV : V → ℝ := fun y => f (Φ.symm y).val
  have hcV : HasCompactSupport fV := hcU.comp_homeomorph Φ.symm.toHomeomorph
  have hsub : tsupport fV ⊆ (fun y : V => (Φ.symm y).val) ⁻¹' tsupport f :=
    tsupport_comp_subset_preimage f (continuous_subtype_val.comp Φ.symm.continuous)
  intro y hy
  obtain ⟨z, hz, rfl⟩ := hcV.tsupport_extend_zero_subset continuous_subtype_val hy
  simpa only [Φ.apply_symm_apply] using hmap (Φ.symm z) (hS (hsub hz))

end RicciFlow.Topology.Manifold
