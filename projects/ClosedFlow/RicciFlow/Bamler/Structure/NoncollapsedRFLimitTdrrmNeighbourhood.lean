/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmExtension
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # The neighbourhood child of `Lem_tdrrm`, over one local child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4848–4859, citing
Bamler II `SYNConvParabNbhd` (journal Theorem 9.24, `synthflow31-arxiv-2.tex` l.6202).
`NoncollapsedRFLimitTdrrmNeighbourhoodStatement` (`NoncollapsedRFLimitTdrrmExtension.lean`) is
closed over one local child:

* `NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement` (l.4848–4859, Theorem 9.24): near a
  point `x ∈ ℛ*(κ ∘ η)`, a family converging along `κ` with radii `> ε` at a nearby point puts
  `x ∈ ℛ*(κ)`.

Proved here: at a point of `ℛ*(κ)` some family converging along `κ` has a positive `liminf` of
radii (`exists_tdrrmConverges_liminf_rowRadius_pos`). The Definition 9.20 witness has
`|Rm| ≤ r⁻²` on `P(ws_k; r)` in the regular part of the row pair; read in the identity chart of
the row (`row_le_rowRadius_of_rmBoundedOn`, by `curvDerivNorm_le_of_rmBoundedOn`), this is an
admissible curvature radius `r` of the row, so `r_Rm(ws_k) ≥ r` for large `k`.

Box #6, `bamStruct_thm_2_5*`, `RadiusTransfer`, `NashTransfer`, `Cor_RRstar_RR`,
`Box210NullEveryStatement`, the star covers and `ℛ = ℛ*` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-! ## The child -/

/-- **Child: smooth convergence spreads from nearby points of large radius** (l.4848–4859,
Bamler II `SYNConvParabNbhd`, journal Theorem 9.24, `synthflow31-arxiv-2.tex` l.6202). Along a
strict subsequence `κ`, let `x ∈ ℛ*(κ ∘ η)` for a further strict subsequence `η` and `ε > 0`.
There is a neighbourhood `U` of `x` such that, if some family `zs` converges along `κ` to `q ∈ U`
with eventually `r_Rm(zs_k) > ε`, then `x ∈ ℛ*(κ)`.

*Why true.* (i) The rows are compact smooth Ricci flows, so `P°(zs_k; D, -T⁻, T⁺)` is unscathed
with `|Rm| ≤ ε⁻²` for `D, T^± ≤ c ε`, and the noncollapsing (2.13) with Bamler I `HKThmNLC`
(as in `noncollapsedRFLimitTdrrmSmooth`) gives a volume floor; Theorem 9.24 (`thm924`, along
the whole of `κ`) gives `P°(q; D, -T⁻, T*) ⊆ ℛ*(κ)`. (ii) If `t(q) ≥ t(x)` the backward part
contains `x` once `U` is small compared with `ε`; if `t(q) < t(x)`, assertion (a) of 9.24 at the
worldline point `x(t(q)) ∈ ℛ`, which survives to `t(x)`, forces `T* > t(x) - t(q)`. (iii) `U` is
a small chart box at `x ∈ ℛ` (`tdrrmSmoothSet_subset_regularPart`); by Bamler II Prop 3.34 and
Theorem 9.12 the chart topology of `ℛ` is the subspace topology, so `x ∈ P°(q; D, -T⁻, T*)`.
If `ε = ⊤` the hypothesis `ε < r_Rm(zs_k)` is false. -/
def NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ η : ℕ → ℕ), StrictMono κ → StrictMono η → ∀ x ∈ L.tdrrmSmoothSet hS hIn (κ ∘ η),
    ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U ∈ 𝓝 x, ∀ q ∈ U,
      ∀ zs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ q zs → (∀ᶠ k in atTop, ε < L.rowRadius (κ k) (zs k)) →
      x ∈ L.tdrrmSmoothSet hS hIn κ

/-! ## A radius floor at points of `ℛ*(κ)` -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- **A regular-part curvature bound is a row radius floor.** If `|Rm| ≤ r⁻²` on `P(q; r)` in
the regular part of the `i`-th row pair, then `r_Rm(q) ≥ r` in the row: in the identity chart of
the row, every point of the ball `B_{g_t}(q, r)` at every time of `[t - r², t + r²] ∩ (-T_i, 0)`
lies in `P(q; r)` (`curvDerivNorm_le_of_rmBoundedOn`). -/
theorem ofReal_le_rowRadius_of_rmBoundedOn (i : ℕ)
    (hI : (L.pairs (some i)).times.OrdConnected) (hIn : (L.pairs (some i)).times.Nontrivial)
    (hc : ∀ a b : (L.pairs (some i)).flow.RegularChart,
      a.toRegularPartChart.Compatible b.toRegularPartChart)
    (q : (L.pairs (some i)).flow.regularPart) {r : ℝ} (hr : 0 < r)
    (hRm : ((L.pairs (some i)).flow.regularPartSpacetime hI hIn hc).RmBoundedOn
      (((L.pairs (some i)).flow.regularPartSpacetime hI hIn hc).parabolicBall q r) (r ^ 2)⁻¹) :
    ENNReal.ofReal r ≤ L.rowRadius i q.val := by
  let c := L.rowIdChart i
  have hopen : ∀ s ∈ limitTimes (L.toSmoothSeq.T i), s ∈ c.openTimes := fun s hs =>
    ⟨hs, self_mem_nhdsWithin⟩
  have ht : ((q.val.time : ℝ)) ∈ c.openTimes := hopen _ q.val.time.2
  have hcenter : c.toSpaceTime (L.rowPoint i q.val, ⟨q.val.time, ht.1⟩) = q.val := rfl
  have hadm : IsCurvatureRadius (L.rowSolution i) (L.rowPoint i q.val) q.val.time r := by
    refine ⟨hr, fun s hs hst y hy => ?_⟩
    have hseg : uIcc (q.val.time : ℝ) s ⊆ c.openTimes := fun z hz =>
      hopen z ((limitTimes_ordConnected _).uIcc_subset q.val.time.2 hs hz)
    have hw : s ∈ Icc ((q.val.time : ℝ) - r ^ 2) ((q.val.time : ℝ) + r ^ 2) :=
      ⟨by linarith [(abs_le.mp hst).1], by linarith [(abs_le.mp hst).2]⟩
    have hcurv := c.curvDerivNorm_le_of_rmBoundedOn hI hIn hc ht hcenter hRm hw hseg hy
    change Real.sqrt (normSq0S ((L.rowSolution i).base.metric s) y 4
      ((L.rowSolution i).base.rm04 s y)) ≤ (r ^ 2)⁻¹ at hcurv
    rwa [← inv_pow] at hcurv
  exact hadm.le_radius

/-- **`Cl_rrm_RRstar_conv` (a), converse** : at a point of `ℛ*(κ)` some family converging along
`κ` has a positive `liminf` of radii (the Definition 9.20 witness, with
`ofReal_le_rowRadius_of_rmBoundedOn`). -/
theorem exists_tdrrmConverges_liminf_rowRadius_pos
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (κ : ℕ → ℕ) {x : L.flow.SpaceTime} (hx : x ∈ L.tdrrmSmoothSet hS hIn κ) :
    ∃ ws : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (κ k))).flow.SpaceTime,
      L.TdrrmConverges κ x ws ∧ 0 < liminf (fun k => L.rowRadius (κ k) (ws k)) atTop := by
  obtain ⟨w⟩ := hx
  refine ⟨w.point, w.converges, ?_⟩
  refine (ENNReal.ofReal_pos.mpr w.scale_pos).trans_le
    (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [w.curvature] with k hk
  obtain ⟨h, hRm⟩ := hk
  exact L.ofReal_le_rowRadius_of_rmBoundedOn (κ k) _ _ _ ⟨w.point k, h⟩ w.scale_pos hRm

end NoncollapsedRFLimit

/-! ## The assembly -/

/-- **`NoncollapsedRFLimitTdrrmNeighbourhoodStatement` over the local child.** The child puts
`x ∈ ℛ*(κ)`, and the Definition 9.20 witness there gives a converging family with a positive
`liminf` of radii (`exists_tdrrmConverges_liminf_rowRadius_pos`). -/
theorem noncollapsedRFLimitTdrrmNeighbourhood_of_child
    (hch : NoncollapsedRFLimitTdrrmNeighbourhoodSmoothStatement) :
    NoncollapsedRFLimitTdrrmNeighbourhoodStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn κ η hκ hη x hx ε hε
  obtain ⟨U, hU, hUx⟩ := hch L hS hIn κ η hκ hη x hx ε hε
  exact ⟨U, hU, fun q hq zs hzs hr =>
    L.exists_tdrrmConverges_liminf_rowRadius_pos hS hIn κ (hUx q hq zs hzs hr)⟩

end RicciFlow.Bamler.Structure
