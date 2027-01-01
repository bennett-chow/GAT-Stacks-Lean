/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Topology.Sequences

/-! Uniform finite nets yield compact-metric Gromov--Hausdorff subsequences. -/
noncomputable section
open Set Metric Filter Topology
namespace GromovHausdorff

/-- Finite-net data on the original spaces, transported through their actual
isometries to the canonical representatives, imply GH precompactness. -/
theorem totallyBounded_range_toGHSpace_of_finset_covers
    {ι : Type*} (X : ι → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {C : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ C)
    (hcover : ∀ i n, ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n) :
    TotallyBounded (range fun i => toGHSpace (X i)) := by
  classical
  have he (i : ι) : Nonempty (X i ≃ᵢ (toGHSpace (X i)).Rep) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (GHSpace.toGHSpace_rep (toGHSpace (X i))).symm
  apply totallyBounded (K := K) hu
  · rintro _ ⟨i, rfl⟩
    let e := (he i).some
    have hd := e.isometry.diam_range
    rw [e.range_eq_univ] at hd
    rw [hd]
    exact hdiam i
  · rintro _ ⟨i, rfl⟩ n
    let e := (he i).some
    obtain ⟨s, hs, hc⟩ := hcover i n
    refine ⟨↑(s.map e.toEquiv.toEmbedding), ?_, ?_⟩
    · simpa only [Finset.coe_sort_coe, Cardinal.mk_coe_finset,
        Finset.card_map, Nat.cast_le] using hs
    · intro y _
      obtain ⟨x, hx, hxy⟩ := hc (e.symm y)
      simp only [mem_iUnion]
      refine ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      change dist y (e x) < u n
      simpa only [← e.dist_eq, e.apply_symm_apply] using hxy

/-- Uniform diameter and finite covering bounds give a subsequence converging
to an actual nonempty compact metric space in Mathlib's canonical GH space. -/
theorem exists_tendsto_subseq_toGHSpace_of_finset_covers
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    {C : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ C)
    (hcover : ∀ i n, ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n) :
    ∃ p : GHSpace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => toGHSpace (X (φ n))) atTop (𝓝 p) := by
  have ht := totallyBounded_range_toGHSpace_of_finset_covers X hu hdiam hcover
  obtain ⟨p, _, φ, hφ, hp⟩ :=
    (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  exact ⟨p, φ, hφ, hp⟩
end GromovHausdorff
