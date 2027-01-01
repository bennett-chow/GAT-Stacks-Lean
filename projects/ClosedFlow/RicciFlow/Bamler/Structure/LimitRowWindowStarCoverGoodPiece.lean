/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarGoodCover

/-! # Limit rows truncated at their pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit`
(l.4471–4480, `I_i = (-T_i, 0]`).

* `LimitRow.truncate`: the row with time domain `D ∩ (-∞, T]`; every other datum is the row's.
  Its slab pair, hence the family `limitRowFamily`, the windows and the window
  correspondences, are definitionally those of the row; only the curvature radius changes
  (its two-sided time window is cut at `T`).
* `truncRows`: the truncated sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- **The row truncated at its pole time**: the time domain is `D ∩ (-∞, T]`; manifold,
metric, kernel, pole, pole time and tolerance are the row's. -/
def truncate (Z : LimitRow.{u} E Y) : LimitRow.{u} E Y where
  M := Z.M
  D :=
    { carrier := Z.D.carrier ∩ Iic Z.T
      regular := Z.D.regular ∩ Iio Z.T
      initial := Z.T
      initial_mem := ⟨Z.window ⟨Z.start_lt.le, le_rfl⟩, mem_Iic.2 le_rfl⟩
      regular_subset := fun _ ht => ⟨Z.D.regular_subset ht.1, mem_Iic.2 (mem_Iio.1 ht.2).le⟩
      regular_isOpen := Z.D.regular_isOpen.inter isOpen_Iio
      regular_mem_nhds := fun ht =>
        inter_mem (Z.D.regular_mem_nhds ht.1) (Iic_mem_nhds (mem_Iio.1 ht.2)) }
  S := ⟨Z.S.base⟩
  interval := Z.interval.inter ordConnected_Iic
  regular := by
    intro t ht
    rw [interior_inter, interior_Iic] at ht
    exact ⟨Z.regular ht.1, ht.2⟩
  flow := Z.flow.mono inter_subset_left
  K := Z.K
  kernel := Z.kernel.mono inter_subset_left
  p := Z.p
  T := Z.T
  tolerance := Z.tolerance
  tolerance_mem := Z.tolerance_mem
  window := subset_inter Z.window fun _ hs => mem_Iic.2 hs.2
  entropy := Z.entropy

end LimitRow

/-- The rows truncated at their poles. -/
abbrev truncRows {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) : ℕ → LimitRow.{u} E Y :=
  fun i => (Z i).truncate

end RicciFlow.Bamler.Structure
