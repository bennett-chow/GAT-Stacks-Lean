/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashRowChartDimPiece
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapter

/-! # The row chart dimension, repaired, and the dimension child of the Nash adapter

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Lemma 9.23 (`Lem_smooth_conv_local`, l.5465)
and Definition 9.11; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_NN_in_limit` (c), l.5306–5325.

The hypothesis `hrow` of `nashSmoothSetChartDim'_of_rowChartDim`
(`NashLocalGaussianAdapter.lean`) is false as stated: nothing makes the ambient times of a row
left-open, so at a bottom time a `0`-dimensional singleton chart is open
(`isOpen_singleton_of_not_leftAccumulation`). This file repairs it.

* `NashRowChartDimStatement' E`: `hrow` for rows whose ambient times are order-connected without
  least element (as in the setting of Section 9.4).
* `nashRowChartDim'`: it holds (`NashSupportRow'.regularChart_dim_eq`).
* `nashSmoothSetChartDim'_of_nashRowChartDim`: `NashSmoothSetChartDimStatement' E` from it, with
  the setting's `ordConnected` and `leftOpen` for the rows.
* `nashSmoothSetChartDim'`: the dimension child, proved.
* `nashLocalGaussianEvery'_of_chartKernelNashLocal'` and
  `nashSmallScaleLowerBound'_of_chartKernelNashLocal'`: the two adapters over Lane C's
  `ChartKernelNashLocalStatement` alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Row charts have dimension `dim E`, repaired.** For a family of restriction-branch rows
`P (some k)` whose ambient times `I (some k)` are order-connected without least element, every
regular chart of a row with a point has dimension `dim E`. The left-openness excludes the
`0`-dimensional singleton charts at an isolated bottom time. -/
def NashRowChartDimStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) (τ₀ Y₀ : ℝ),
    (∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) →
    (∀ k, (I (some k)).OrdConnected) → (∀ k, ∀ t ∈ I (some k), ∃ s ∈ I (some k), s < t) →
    ∀ (k : ℕ) (c : (P (some k)).flow.RegularChart), c.Carrier × c.times →
      c.dim = Module.finrank ℝ E

variable {E}

/-- **The repaired row chart dimension holds** (`NashSupportRow'.regularChart_dim_eq`). -/
theorem nashRowChartDim' : NashRowChartDimStatement'.{u} E := by
  intro I P τ₀ Y₀ ρ hIo hIl k c p
  exact (ρ k).regularChart_dim_eq (hIo k) (hIl k) c p

/-- The dimension child from the repaired row chart dimension, with the setting's
`ordConnected` and `leftOpen` for the rows (Lane C's
`exists_regularChart_dim_eq_of_mem_smoothSet`). -/
theorem nashSmoothSetChartDim'_of_nashRowChartDim (h : NashRowChartDimStatement'.{u} E) :
    NashSmoothSetChartDimStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ _ ρ x hx hlt
  exact exists_regularChart_dim_eq_of_mem_smoothSet hS hS.ordConnected_times hIn
    hS.regularPartsCompatible'
    (h P τ₀ Y₀ ρ (fun k => hS.ordConnected (some k)) (fun k => hS.leftOpen (some k))) x hx hlt

/-- **The dimension child of the Nash adapter, proved**: in the primed setting, every point of
`ℛ*` below a later limit time lies on a `dim E`-dimensional regular chart of the limit. -/
theorem nashSmoothSetChartDim' : NashSmoothSetChartDimStatement'.{u} E :=
  nashSmoothSetChartDim'_of_nashRowChartDim nashRowChartDim'

/-- **The every-scale local Gaussian bound from the generic chart Gaussian alone.** -/
theorem nashLocalGaussianEvery'_of_chartKernelNashLocal' (hK : ChartKernelNashLocalStatement) :
    NashLocalGaussianEveryStatement'.{0} E :=
  nashLocalGaussianEvery'_of_chartKernelNashLocal hK nashSmoothSetChartDim'

/-- **Theorem 15.45(c)′, lower half, from the generic chart Gaussian alone.** -/
theorem nashSmallScaleLowerBound'_of_chartKernelNashLocal' (hK : ChartKernelNashLocalStatement) :
    NashSmallScaleLowerBoundStatement'.{0} E :=
  nashSmallScaleLowerBound'_of_chartKernelNashLocal hK nashSmoothSetChartDim'

end RicciFlow.Bamler.Structure
