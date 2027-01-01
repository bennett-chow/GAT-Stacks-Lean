/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas
/-! # Openness of the original smooth locus below a terminal time
Point-convergence equivalence preserves smooth witnesses. The actual atlas
covers the original smooth locus even though it lies along a further subsequence.
Its open images establish openness without identifying two reindexed smooth loci.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
/-- Equal point-convergence predicates define the same smooth locus. -/
theorem smoothSet_congr_pointConvergence
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J J' : Set ℝ}
    (C C' : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P)
    (h : ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
      C.PointConvergesWithin t x J ↔ C'.PointConvergesWithin t x J') :
    smoothSet C J hI hIn hcompat = smoothSet C' J' hI hIn hcompat := by
  ext z
  constructor
  · rintro ⟨w⟩
    exact ⟨{ w with converges := (h _ _).mp w.converges }⟩
  · rintro ⟨w⟩
    exact ⟨{ w with converges := (h _ _).mpr w.converges }⟩

/-- The actual convergence atlas makes the original strict-past smooth locus open. -/
theorem isOpen_smoothSet_strictPast_of_setting
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hc : RegularPartsCompatible P) {T : ℝ} (hT : IsGreatest (I none) T) :
    IsOpen (smoothSet C J hI hIn hc ∩ {z | (z.time : ℝ) < T}) := by
  obtain ⟨ns, _hns, ι, _hι, Q, hcover, _hLF, _htrans, _hheat, _htime, _hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  have ho : IsOpen (⋃ a, range (Q a).lim.toSpaceTime) :=
    isOpen_iUnion fun a => (Q a).lim.isOpen_range_toSpaceTime
  rw [hcover] at ho
  have heq : {z : (P none).flow.SpaceTime | ∃ s ∈ I none, (z.time : ℝ) < s} =
      {z | (z.time : ℝ) < T} := by
    ext z
    constructor
    · rintro ⟨t, ht, hzt⟩
      exact hzt.trans_le (hT.2 ht)
    · intro hz
      exact ⟨T, hT.1, hz⟩
  rw [heq] at ho
  exact ho
end Bamler.MetricFlow.SmoothConvergence
