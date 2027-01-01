/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CoreTestTransport
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # Smooth compact pullback tests on a fixed compact portion of a core -/
noncomputable section
open Set Function Manifold Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Localize the pullback of an actual target test to a compact source set.
One smooth compact test agrees exactly with the pullback throughout that set. -/
theorem exists_smooth_compact_core_pullback_test
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {φ : N → ℝ} (hφ : ContMDiff J 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ ∀ x : U, x.val ∈ Q → f x.val = φ (Φ x).val := by
  classical
  obtain ⟨χ, hχ, hcχ, hone, hsχ, _⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hQ U.isOpen hQU
  let χU : U → ℝ := fun x => χ x.val
  have hcU : HasCompactSupport χU := by
    have hind : _root_.Topology.IsInducing (Subtype.val : U → M) :=
      _root_.Topology.IsEmbedding.subtypeVal.isInducing
    apply HasCompactSupport.of_support_subset_isCompact (hind.isCompact_preimage' hcχ ?_)
    · intro x hx
      exact subset_tsupport χ hx
    · exact fun x hx => ⟨⟨x, hsχ hx⟩, rfl⟩
  let F : U → ℝ := fun x => χ x.val * φ (Φ x).val
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F :=
    (hχ.comp contMDiff_subtype_val).mul
      (hφ.comp (contMDiff_subtype_val.comp Φ.contMDiff))
  have hcF : HasCompactSupport F := hcU.mul_right
  let f := (Subtype.val : U → M).extend F 0
  have hsf : tsupport f ⊆ U :=
    (hcF.tsupport_extend_zero_subset continuous_subtype_val).trans
      (fun _ ⟨x, _, hxy⟩ => hxy ▸ x.property)
  refine ⟨f, hF.extend_zero hcF, hcF.extend_zero continuous_subtype_val, hsf, ?_⟩
  intro x hx
  have he : χ x.val = 1 := (hone.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  change (Subtype.val : U → M).extend F 0 x.val = _
  rw [Subtype.val_injective.extend_apply]
  change χ x.val * φ (Φ x).val = _
  rw [he, one_mul]

end RicciFlow.Topology.Manifold
