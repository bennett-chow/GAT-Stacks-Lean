/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CorePartialDiffeomorph
import RicciFlow.Geometry.Manifold.CompactFamilyTransport

/-! # The actual zero-extended family on an open geometric core -/
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]

/-- The canonical zero extension through a fixed open-core diffeomorphism
preserves joint within smoothness and one compact support for the whole family. -/
theorem smooth_compact_core_family_transport
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (x₀ : M) (y₀ : N)
    {S : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (S ×ˢ univ))
    {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hz : ∀ t ∈ S, ∀ x ∉ Q, u t x = 0) :
    let q := fun t => (Subtype.val : V → N).extend
      (fun y : V => u t (Φ.symm y).val) 0
    ∃ L : Set N, IsCompact L ∧ L ⊆ V ∧
      (∀ t ∈ S, tsupport (q t) ⊆ L) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N => q p.1 p.2) (S ×ˢ univ) ∧
      (∀ t, ∀ x : U, q t (Φ x).val = u t x.val) ∧
      (∀ t, ∀ y ∉ V, q t y = 0) := by
  classical
  let e := corePartialDiffeomorph U V Φ x₀ y₀
  let q := fun t => (Subtype.val : V → N).extend
    (fun y : V => u t (Φ.symm y).val) 0
  have heq : (fun t => e.target.indicator (fun y => u t (e.symm y))) = q := by
    funext t y
    by_cases hy : y ∈ V
    · change (V : Set N).indicator (fun z => u t
          ((Subtype.val : V → N).extend (fun z : V => (Φ.symm z).val) (fun _ => x₀) z)) y =
        (Subtype.val : V → N).extend (fun z : V => u t (Φ.symm z).val) 0 y
      rw [indicator_of_mem hy, Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : V),
        Subtype.val_injective.extend_apply _ _ (⟨y, hy⟩ : V)]
    · have hnot : ¬ ∃ z : V, z.val = y := by
        rintro ⟨z, rfl⟩
        exact hy z.property
      change (V : Set N).indicator (fun z => u t (e.symm z)) y =
        (Subtype.val : V → N).extend (fun z : V => u t (Φ.symm z).val) (0 : N → ℝ) y
      rw [indicator_of_notMem hy, Function.extend_apply' _ _ _ hnot]
      rfl
  have h := RicciFlow.Geometry.Manifold.compact_family_transport e hu hQ hQU hz
  have heq' : ∀ t, e.target.indicator (fun y => u t (e.symm y)) = q t :=
    fun t => congrFun heq t
  dsimp only at h
  simp_rw [heq'] at h
  refine ⟨e '' Q, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
  intro t x
  simp only [Subtype.val_injective.extend_apply, Φ.symm_apply_apply]

end RicciFlow.Topology.Manifold
