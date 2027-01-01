/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance

/-! # Actual open smooth-limit slices and P-star neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal ENNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence

/-- Any admitted comparison time gives an open strict-past part of the original smooth locus. -/
theorem isOpen_smoothSet_strictPast_of_mem_time
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P) {T : ℝ} (hT : T ∈ I none) :
    IsOpen (smoothSet C J hI hIn hc ∩ {z | (z.time : ℝ) < T}) := by
  obtain ⟨ns, _hns, ι, _hι, Q, hcover, _hLF, _htrans, _hheat, _htime, _hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  have ho : IsOpen (⋃ a, range (Q a).lim.toSpaceTime) :=
    isOpen_iUnion fun a => (Q a).lim.isOpen_range_toSpaceTime
  rw [hcover] at ho
  have ht : IsOpen {z : (P none).flow.SpaceTime | (z.time : ℝ) < T} :=
    isOpen_lt (P none).flow.continuous_time continuous_const
  have he : (smoothSet C J hI hIn hc ∩ {z | ∃ s ∈ I none, (z.time : ℝ) < s}) ∩
      {z | (z.time : ℝ) < T} = smoothSet C J hI hIn hc ∩ {z | (z.time : ℝ) < T} := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, T, hT, hz.2⟩, hz.2⟩⟩
  exact he ▸ ho.inter ht

end Bamler.MetricFlow.SmoothConvergence

namespace Bamler.MetricFlow.SliceManifold

/-- The original P-star spatial condition is open on each actual slice manifold. -/
theorem isOpen_preimage_parabolicNeighborhood
    {I : Set ℝ} (F : MetricFlow.{u} I) {t : ℝ} (ht : t ∈ I) (d : ℕ)
    (q : F.SpaceTime) (A m p : ℝ≥0) (hb : (q.time : ℝ) - m ∈ I) :
    IsOpen {z : SliceManifold F t d |
      z.val.val ∈ F.parabolicNeighborhood q A m p hb} := by
  have ho := (F.isOpen_parabolicNeighborhood_slice q A m p hb ⟨t, ht⟩).preimage
    (continuous_toSlice (F := F) (n := d) ht)
  convert ho using 1
  ext z
  change (z.val.val ∈ F.parabolicNeighborhood q A m p hb) ↔
    (⟨⟨t, ht⟩, toSlice ht z⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood q A m p hb
  rw [mk_toSlice]

end Bamler.MetricFlow.SliceManifold
