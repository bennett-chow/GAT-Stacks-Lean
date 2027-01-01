/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRegularDimension
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.SmoothSetChartDim
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart

/-! # Every point of `ℛ*` of a noncollapsed `𝔽`-limit lies on an `n`-dimensional chart

Bamler III, arXiv:2009.03243v2, Subsection 2.3 and Subsection 15.1 (l.4552–4561); Bamler II,
Lemma 9.23 and Theorem 9.21. This file proves `NoncollapsedRFLimitSmoothSetChartDimStatement`
(`NoncollapsedRFLimitRegularDimension.lean`) with no child.

## Proof

* **Rows.** The row pair `𝒳^k` is the support pair of `μ_k`, which has full support at every
  time (`NoncollapsedRFLimit.row_support_eq_univ`), so it is flow isometric to the metric flow of
  the Ricci flow `(M_k, g_k)` (`ofConjugateHeatFlowSupportFlowIsometry`). The identity chart of
  that flow (`regularChartOfRicciFlowOn`, dimension `n`) carried through the isometry is an
  `n`-dimensional regular chart of `𝒳^k` whose image is all of space-time. Two regular charts
  through a common point have the same dimension, so every regular chart of `𝒳^k` with a point
  has dimension `n` (`NoncollapsedRFLimit.row_regularChart_dim_eq`).
* **Limit.** The generic `exists_regularChart_dim_eq_of_mem_smoothSet` (Lemma 9.23 and the local
  diffeomorphisms of the atlas form) then applies; the limit times `(-T_∞, 0)` have a later time
  above every time.

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **The `n`-dimensional chart of a row covering its whole space-time**: the identity chart of
the Ricci flow `(M_k, g_k)` carried to the support pair `𝒳^k` of `μ_k`. -/
def rowFullChart (k : ℕ) : (L.pairs (some k)).flow.RegularChart :=
  (regularChartOfRicciFlowOn (limitTimes_ordConnected (L.toSmoothSeq.T k))
      (limitTimes_leftOpen (L.toSmoothSeq.T k)) (L.toSmoothSeq.isRicciFlowOn k)
      (L.toSmoothSeq.isKernel k)).mapFlowIsometry
    (ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ k) subset_rfl
      fun t => L.row_support_eq_univ k t).symm

theorem rowFullChart_dim (k : ℕ) : (L.rowFullChart k).dim = n :=
  rfl

/-- The full row chart covers the whole space-time of `𝒳^k`. -/
theorem exists_rowFullChart_toSpaceTime_eq (k : ℕ) (w : (L.pairs (some k)).flow.SpaceTime) :
    ∃ p, (L.rowFullChart k).toSpaceTime p = w := by
  obtain ⟨t, y⟩ := w
  let iso := ofConjugateHeatFlowSupportFlowIsometry (L.toSmoothSeq.μ k) subset_rfl
    fun t => L.row_support_eq_univ k t
  refine ⟨(iso.slice t y, t), ?_⟩
  change (⟨t, iso.symm.slice t (iso.slice t y)⟩ : (L.pairs (some k)).flow.SpaceTime) = ⟨t, y⟩
  rfl

/-- **Every regular chart of a row with a point has dimension `n`.** -/
theorem row_regularChart_dim_eq (k : ℕ) (c : (L.pairs (some k)).flow.RegularChart)
    (p : c.Carrier × c.times) : c.dim = n := by
  obtain ⟨a, s, hs⟩ := p
  obtain ⟨⟨b, r, hr⟩, hq⟩ := L.exists_rowFullChart_toSpaceTime_eq k (c.toSpaceTime (a, ⟨s, hs⟩))
  exact RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c (L.rowFullChart k) hs hr hq.symm

end NoncollapsedRFLimit

/-- **Every point of `ℛ*(L)` lies on an `n`-dimensional regular chart of the limit.** -/
theorem noncollapsedRFLimitSmoothSetChartDim : NoncollapsedRFLimitSmoothSetChartDimStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn z hz
  have htL : (z.time : ℝ) ∈ limitTimes Tinf := L.limit.subset z.time.2
  exact exists_regularChart_dim_eq_of_mem_smoothSet hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' (L.row_regularChart_dim_eq) z hz (limitTimes_exists_gt htL)

end RicciFlow.Bamler.Structure
