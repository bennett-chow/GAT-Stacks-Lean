/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceCompactRetraction

/-! # One smooth retraction for a compact part of the target slice -/
noncomputable section
open Set Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- One smooth Euclidean projection serves every local inverse chart meeting
a nonempty compact target. The fixed set contains an open neighborhood of
the original compact, so its restriction agrees with the manifold identity
and all of its jets there. -/
theorem closedRegularSlice_exists_compact_smooth_retraction
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (K : Set M) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (U : Opens M) (n : ℕ) (e : U → EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n) → U) (L : Set U) (T : Opens (EuclideanSpace ℝ (Fin n))),
      K ⊆ U ∧ IsCompact L ∧ Subtype.val ⁻¹' K ⊆ interior L ∧
      ContMDiff (𝓡 d) (𝓡 n) ∞ e ∧ _root_.Topology.IsEmbedding e ∧
      (∀ p, Injective (mfderiv (𝓡 d) (𝓡 n) e p)) ∧
      e '' interior L ⊆ T ∧ ContMDiffOn (𝓡 n) (𝓡 d) ∞ q T ∧ ∀ p ∈ L, q (e p) = p := by
  classical
  obtain ⟨U, n, e, inc, smooth, emb, imm⟩ :=
    closedRegularSlice_exists_compact_embedding (d := d) K hK
  let A : Set U := Subtype.val ⁻¹' K
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) U
  have hA : IsCompact A := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    (fun x hx => ⟨⟨x, inc hx⟩, rfl⟩)
  obtain ⟨L, hL, inside, _⟩ := exists_compact_between hA isOpen_univ (subset_univ A)
  obtain ⟨p, hp⟩ := hne
  have ne : L.Nonempty :=
    ⟨⟨p, inc hp⟩, interior_subset (inside (show (⟨p, inc hp⟩ : U) ∈ A from hp))⟩
  obtain ⟨q, _, fix, near⟩ :=
    closedRegularSlice_nearest_foot_near_compact_interior e smooth emb imm L hL ne
  choose V opened mem regular using fun p : interior L => near p p.property
  let T : Opens (EuclideanSpace ℝ (Fin n)) := ⟨⋃ p, V p, isOpen_iUnion opened⟩
  refine ⟨U, n, e, q, L, T, inc, hL, inside, smooth, emb, imm, ?_, ?_, fix⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem ⟨p, hp⟩⟩
  · exact ContMDiffOn.iUnion_of_isOpen regular opened

end RicciFlow.VolumeDichotomy
