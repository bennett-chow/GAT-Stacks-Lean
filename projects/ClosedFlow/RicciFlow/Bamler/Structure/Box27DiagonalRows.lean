/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Tangent
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitNonempty
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling

/-! # Parabolically rescaled rows of a Subsection 2.3 sequence

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, Subsection "Tangent flows of the
limit" (l.4120–4163): the rows `𝒳^{i, -t_∞, λ}` obtained from a smooth row by the time shift
`-t₀` and the parabolic rescaling by `λ`, with the rescaled conjugate heat kernel of a point
`(y, t₀)`; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.643 (the rows of Subsection
2.3).

`RowChoice S` records a row `j` of `S`, a time `t₀` of it, a point `y`, a factor `c = λ² > 0`
and a depth `d > 0` with `t₀ - d` still above `-T_j`. Its row is
`(M_j, c g_{j, t₀ + s/c})` over `(-c d, 0)`, with the rescaled kernel
`c^{-n/2} K_j(·, t₀ + ·/c; ·, t₀ + ·/c)` and the backward kernel flow of `(y, 0)`, built on the
closed window `(-c d, 0]` (`RowChoice.closedFlow`). `rows S r` is the `SmoothSeq` of a sequence of
choices. The only nontrivial field, `lim_{s ↗ 0} Var = 0`, is the `H_n`-concentration bound
`Var(ν_{y,0;s}) ≤ H_n |s|` (pinned `isHConcentrated_metricFlowOfRicciFlowOn`).

These rows are shared by box #2 (`Box27TangentDiagonalRowsStatement`) and box #4
(`Box211TangentDiagonalNashStatement`, whose rows are the same `rescaledMetricFamily` and
`rescaledKernel`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- **The data of one rescaled row** (Bamler II, l.4124–4128): a row `j`, a time `t₀` of it, a
point `y ∈ M_j`, a factor `c = λ² > 0` and a depth `d > 0` with `-T_j < t₀ - d`. -/
structure RowChoice where
  /-- The row `j`. -/
  j : ℕ
  /-- The basepoint time `t₀`. -/
  t₀ : ℝ
  /-- `t₀ ∈ (-T_j, 0)`. -/
  t₀_mem : t₀ ∈ limitTimes (S.T j)
  /-- The basepoint `y`. -/
  y : S.M j
  /-- The factor `c = λ²`. -/
  c : ℝ
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- The depth `d` (in the unrescaled time). -/
  d : ℝ
  /-- `d > 0`. -/
  d_pos : 0 < d
  /-- `t₀ - d ≥ -T_j`. -/
  d_le : ENNReal.ofReal (d - t₀) ≤ S.T j

namespace RowChoice

variable {S} (r : RowChoice S)

/-- The rescaled metrics `c g_{j, t₀ + s/c}`. -/
abbrev metric : ℝ → SmoothRiemannianMetric (𝓡 n) (S.M r.j) :=
  rescaledMetricFamily (S.g r.j) r.c r.c_pos r.t₀

/-- The rescaled kernel `c^{-n/2} K_j(x, t₀ + t/c; y, t₀ + s/c)`. -/
abbrev kernel : KernelFunction (S.M r.j) :=
  rescaledKernel n (S.K r.j) r.c r.t₀

/-- The lifespan `c d` of the rescaled row. -/
def T : ℝ≥0∞ := ENNReal.ofReal (r.c * r.d)

theorem T_pos : 0 < r.T := ENNReal.ofReal_pos.2 (mul_pos r.c_pos r.d_pos)

/-- The closed window `(-c d, 0]`. -/
abbrev window : Set ℝ := Ioc (-(r.c * r.d)) 0

theorem zero_mem_window : (0 : ℝ) ∈ r.window :=
  ⟨neg_lt_zero.2 (mul_pos r.c_pos r.d_pos), le_rfl⟩

theorem limitTimes_subset_window : limitTimes r.T ⊆ r.window := by
  intro s hs
  refine ⟨?_, hs.1.le⟩
  have h := hs.2
  rw [T, ENNReal.ofReal_lt_ofReal_iff (mul_pos r.c_pos r.d_pos)] at h
  linarith

/-- The closed window lies in the rescaled original time set. -/
theorem window_subset : r.window ⊆ (fun s => r.t₀ + s / r.c) ⁻¹' limitTimes (S.T r.j) := by
  intro s hs
  have hc := r.c_pos
  have ht := r.t₀_mem
  have h1 : s / r.c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
  have h2 : -r.d < s / r.c := by
    rw [lt_div_iff₀ hc]
    linarith [hs.1]
  refine ⟨by linarith [ht.1], ?_⟩
  refine lt_of_lt_of_le ?_ r.d_le
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [ht.1])]
  linarith

/-- The rescaled metrics are a Ricci flow on the closed window. -/
theorem isRicciFlowOn_window :
    RicciFlow.Geometry.Flow.IsRicciFlowOn r.metric r.window :=
  ((S.isRicciFlowOn r.j).parabolic r.c r.c_pos r.t₀).mono r.window_subset

/-- The rescaled kernel is a full evolving heat kernel on the closed window. -/
theorem isKernel_window : IsEvolvingHeatKernelOn r.metric r.window r.kernel := by
  have h := ((S.isKernel r.j).parabolic_rescale (S.isRicciFlowOn r.j).metric_local_extension
    r.c r.c_pos r.t₀).mono r.window_subset
  rwa [finrank_euclideanSpace_fin] at h

/-- The metric flow of the rescaled row on the closed window `(-c d, 0]`. -/
abbrev closedFlow : MetricFlow.{0} r.window :=
  metricFlowOfRicciFlowOn ordConnected_Ioc r.isRicciFlowOn_window r.isKernel_window

/-- The rescaled Ricci flow on `(-c d, 0)`. -/
theorem isRicciFlowOn : RicciFlow.Geometry.Flow.IsRicciFlowOn r.metric (limitTimes r.T) :=
  r.isRicciFlowOn_window.mono r.limitTimes_subset_window

/-- The rescaled kernel on `(-c d, 0)`. -/
theorem isKernel : IsEvolvingHeatKernelOn r.metric (limitTimes r.T) r.kernel :=
  r.isKernel_window.mono r.limitTimes_subset_window

/-- The metric flow of the rescaled row over `(-c d, 0)`. -/
abbrev flow : MetricFlow.{0} (limitTimes r.T) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected r.T) r.isRicciFlowOn r.isKernel

/-- The rescaled conjugate heat kernel of `(y, 0)`, i.e. of `(y, t₀)` before rescaling. -/
def μ : r.flow.ConjugateHeatFlow :=
  kernelFlowFrom r.closedFlow ⟨0, r.zero_mem_window⟩ r.y r.limitTimes_subset_window
    fun _ hs => hs.1.le

/-- The metric flow pair of the rescaled row: the support pair of `ν_{y,0;·}`. -/
abbrev pair : MetricFlowPair.{0} (limitTimes r.T) :=
  MetricFlowPair.ofConjugateHeatFlowSupport r.μ

/-- `Var(ν_{y,0;s}) ≤ H_n |s|`. -/
theorem variance_le (s : limitTimes r.T) :
    metricVariance (r.μ.probability s) ≤ (bamlerHn n : ℝ) * (0 - s) := by
  have hH := isHConcentrated_metricFlowOfRicciFlowOn ordConnected_Ioc r.isRicciFlowOn_window
    r.isKernel_window ⟨s, r.limitTimes_subset_window s.2⟩ ⟨0, r.zero_mem_window⟩
    (show (s : ℝ) ≤ 0 from s.2.1.le) r.y r.y
  rw [finrank_euclideanSpace_fin] at hH
  have hH' : MeasureTheory.metricVariance (r.μ.probability s : Measure (r.flow.Slice s))
      (r.μ.probability s) ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - s)) := by
    calc _ ≤ _ := hH
      _ = _ := by
        have he : edist (show r.closedFlow.Slice ⟨0, r.zero_mem_window⟩ from r.y) r.y = 0 :=
          edist_self _
        rw [he]
        simp
  rw [NonemptyWitness.structureVariance_eq _ (hH'.trans_lt ENNReal.ofReal_lt_top).ne]
  have hnn : 0 ≤ (bamlerHn n : ℝ) * (0 - s) := mul_nonneg (bamlerHn n).2 (by linarith [s.2.1])
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH'
  rwa [ENNReal.toReal_ofReal hnn] at h2

/-- `lim_{s ↗ 0} Var(ν_{y,0;s}) = 0`. -/
theorem variance_tendsto : Tendsto (fun s => metricVariance (r.μ.probability s))
    (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
  have htime : Tendsto (fun s : limitTimes r.T => (s : ℝ)) (comap Subtype.val (𝓝[<] (0 : ℝ)))
      (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun s : limitTimes r.T => (bamlerHn n : ℝ) * (0 - s))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (0 : ℝ))).sub htime).const_mul (bamlerHn n : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun s => ?_)
    r.variance_le
  unfold metricVariance
  exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity

end RowChoice

/-- **The sequence of rescaled rows** of a sequence of choices `r k` (Bamler II, l.4143–4163). -/
def rows (r : ℕ → RowChoice S) : SmoothSeq n where
  M k := S.M (r k).j
  T k := (r k).T
  T_pos k := (r k).T_pos
  g k := (r k).metric
  isRicciFlowOn k := (r k).isRicciFlowOn
  K k := (r k).kernel
  isKernel k := (r k).isKernel
  μ k := (r k).μ
  variance_tendsto k := (r k).variance_tendsto

theorem rows_T (r : ℕ → RowChoice S) (k : ℕ) :
    (S.rows r).T k = ENNReal.ofReal ((r k).c * (r k).d) :=
  rfl

theorem rows_pair (r : ℕ → RowChoice S) (k : ℕ) : (S.rows r).pair k = (r k).pair :=
  rfl

end SmoothSeq

end RicciFlow.Bamler.Structure
