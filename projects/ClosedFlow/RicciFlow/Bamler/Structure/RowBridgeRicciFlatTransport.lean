/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRowBridge
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Transport (c2) of the row bridge: `Ric = 0` reaches `L`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the extension `𝒳_0 = {x_max}` of
Subsection 2.3 (l.647–648), used in the proof of Theorem 2.16.

* `rowBridgeRicciFlatTransport`: the frozen statement `RowBridgeRicciFlatTransportStatement`,
  with no children. A chart of `L.regSpacetime` is the restriction of a regular chart `c` of
  `L.flow` (`IsHConcentrated.regularPartSpacetime_atlas`). Pulled back by the inverse of the
  identification (`RegularChart.mapFlowIsometry`) and lifted through the open,
  left-accumulating time restriction `(-T_∞, 0) ⊆ R.times`
  (`RegularChart.liftTimeRestrictionOfLeftAccumulation`), it is a regular chart of `R.flow`
  with the same metrics. Its points at relatively interior times are regular points of
  `R.flow` at times in `(s - 1, 0)`, so `metricRicciAt = 0` there, and `metricRicciAt` applied
  to `(v, w)` is `ricciTensor v w` (`metricRicciAt_apply_eq_ricciTensor`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- The times `(-T_∞, 0)` of `L.limit` form an open set. -/
private theorem isOpen_limit_times {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) : IsOpen L.limit.times := by
  rw [L.times_eq]
  exact (isOpen_lt continuous_id continuous_const).inter
    (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)

/-- Every point of an open set of times is a left-accumulation time of it. -/
private theorem isLeftAccumulationTime_of_isOpen {U : Set ℝ} (hU : IsOpen U) {t : ℝ}
    (ht : t ∈ U) : IsLeftAccumulationTime U t := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hm := lt_min hε hr
  have h1 := min_le_left ε r
  have h2 := min_le_right ε r
  refine ⟨t - min ε r / 2, hball ?_, by linarith, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **(c2) `Ric = 0` reaches `L`** (`RowBridgeRicciFlatTransportStatement`), with no
children. -/
theorem rowBridgeRicciFlatTransport {n : ℕ} [NeZero n] :
    RowBridgeRicciFlatTransportStatement n := by
  intro Y₀ τ₀ Tinf L R ι hRic φ hφa hφ p v w
  obtain ⟨c, rfl⟩ : ∃ c : L.flow.RegularChart, c.toRegularPartChart = φ := hφa
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) := by
    have hφ' : c.dim ≠ 0 := hφ
    exact ⟨by simpa using hφ'⟩
  have hLo := isOpen_limit_times L
  let c' : R.flow.RegularChart :=
    (c.mapFlowIsometry ι.iso.symm).liftTimeRestrictionOfLeftAccumulation
      (hLo.preimage continuous_subtype_val) (fun t => isLeftAccumulationTime_of_isOpen hLo t.2)
  have hsL : (p.2 : ℝ) ∈ L.limit.times := c.times_subset p.2.2.1
  have hreg : c'.toSpaceTime (p.1, ⟨p.2, p.2.2.1⟩) ∈ thm1550Reg R.flow ((p.2 : ℝ) - 1) := by
    refine ⟨⟨c', ?_, _, rfl⟩, ?_, ?_⟩
    · change c.times ∈ 𝓝[R.times] (p.2 : ℝ)
      have h := p.2.2.2
      rw [hLo.nhdsWithin_eq hsL] at h
      exact mem_nhdsWithin_of_mem_nhds h
    · change (p.2 : ℝ) - 1 < p.2
      linarith
    · exact (L.limit.subset hsL).1
  have h := hRic ((p.2 : ℝ) - 1) c' p.2 p.2.2.1 p.1 hreg
  have h3 := DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (c'.metric p.2) p.1 v w
  exact h3.symm.trans (by rw [h]; rfl)

end RicciFlow.Bamler.Structure
