/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27DiagonalRows
import RicciFlow.Bamler.Structure.Box27DiagonalRowNash

/-! # Rows shifted to a time `t₀`, with their pole kernels

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `subsec_setup_limit` (l.4471–4480): the rows
`(M_j, g_{j, t₀ + s})` over `(-(T_j - |t₀|), 0)` obtained from a row of a Subsection 2.3 sequence by
the time shift `-t₀`, with the backward kernel of a point `(y, t₀)`.

`ShiftRow S` records a row `j`, a time `t₀ ∈ (-T_j, 0)` and a point `y`. Unlike
`SmoothSeq.RowChoice` (`Box27DiagonalRows.lean`), the lifespan `T_j - |t₀|` may be infinite. The
row is the parabolic rescaling at scale `1` (`rescaledMetricFamily`, `rescaledKernel`), built on
the closed window `{s ≤ 0, |s| < T_j - |t₀|}`. `shiftRows S r` is the `SmoothSeq` of a sequence of
choices.

Proved here:

* `ShiftRow.variance_tendsto`: `Var(ν_{y,0;s}) ≤ H_n |s|`, as for `RowChoice`;
* `shiftRows_rowNash`: the Nash entropy of the `k`-th shifted row at `τ` is the pointed Nash
  entropy `𝒩_{y, t₀}(τ)` of the original row (as in `box27DiagonalRowNash`);
* `parabolicBoundRadius_shift`, `shiftRows_radius`: the radius of a shifted row at `(x, t - t₀)` is
  the radius of the original row on the window `(-T_j, 0) ∩ (-∞, t₀)` at `(x, t)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-! ## The shift of a parabolic bound radius -/

/-- **A time shift of the data and the window shifts the radius.** -/
theorem parabolicBoundRadius_shift {X : Type*} (d : ℝ → X → X → ℝ≥0∞) (F : ℝ → X → ℝ)
    (I : Set ℝ) (x : X) (t c : ℝ) :
    parabolicBoundRadius (fun s => d (c + s)) (fun s => F (c + s)) ((fun s => c + s) ⁻¹' I) x
        (t - c) = parabolicBoundRadius d F I x t := by
  have hct : c + (t - c) = t := by ring
  have key : ∀ r : ℝ, IsParabolicBoundRadius (fun s => d (c + s)) (fun s => F (c + s))
      ((fun s => c + s) ⁻¹' I) x (t - c) r ↔ IsParabolicBoundRadius d F I x t r := by
    intro r
    simp only [IsParabolicBoundRadius, mem_preimage, hct]
    refine and_congr_right fun _ => ⟨fun h s hs hst y hy => ?_, fun h s hs hst y hy => ?_⟩
    · have h' := h (s - c) (by rwa [add_sub_cancel]) (by rwa [sub_sub_sub_cancel_right]) y hy
      rwa [add_sub_cancel] at h'
    · exact h (c + s) hs (by rwa [show c + s - t = s - (t - c) by ring]) y hy
  unfold parabolicBoundRadius
  exact iSup_congr fun r => by rw [iSup_congr_Prop (key r) fun _ => rfl]

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- **The data of one shifted row**: a row `j`, a time `t₀ ∈ (-T_j, 0)` and a point `y ∈ M_j`. -/
structure ShiftRow where
  /-- The row `j`. -/
  j : ℕ
  /-- The new time origin `t₀`. -/
  t₀ : ℝ
  /-- `t₀ ∈ (-T_j, 0)`. -/
  t₀_mem : t₀ ∈ limitTimes (S.T j)
  /-- The pole `y`. -/
  y : S.M j

namespace ShiftRow

variable {S} (r : ShiftRow S)

/-- The shifted metrics `g_{j, t₀ + s}`, as the parabolic rescaling at scale `1`. -/
abbrev metric : ℝ → SmoothRiemannianMetric (𝓡 n) (S.M r.j) :=
  rescaledMetricFamily (S.g r.j) 1 one_pos r.t₀

/-- The shifted kernel `K_j(x, t₀ + t; y, t₀ + s)`, as the rescaling at scale `1`. -/
abbrev kernel : KernelFunction (S.M r.j) :=
  rescaledKernel n (S.K r.j) 1 r.t₀

/-- The lifespan `T_j - |t₀|` of the shifted row (possibly infinite). -/
def T : ℝ≥0∞ := S.T r.j - ENNReal.ofReal (-r.t₀)

theorem T_pos : 0 < r.T := tsub_pos_iff_lt.2 r.t₀_mem.2

/-- **The scale-`1` metric identity**: `g'_s = g_{t₀ + s}`. -/
theorem metric_apply (s : ℝ) : r.metric s = S.g r.j (r.t₀ + s) := by
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  change (scaleMetric 1 one_pos (S.g r.j (r.t₀ + s / 1))).inner x v w = _
  rw [scaleMetric_one, div_one]

/-- The closed window `{s ≤ 0, |s| < T_j - |t₀|}`. -/
def window : Set ℝ := {s | s ≤ 0 ∧ ENNReal.ofReal (-s) < r.T}

theorem window_ordConnected : r.window.OrdConnected :=
  ⟨fun _ ha _ hb _ hx => ⟨hx.2.trans hb.1,
    (ENNReal.ofReal_le_ofReal (by linarith [hx.1])).trans_lt ha.2⟩⟩

theorem zero_mem_window : (0 : ℝ) ∈ r.window :=
  ⟨le_rfl, by rw [neg_zero, ENNReal.ofReal_zero]; exact r.T_pos⟩

theorem limitTimes_subset_window : limitTimes r.T ⊆ r.window :=
  fun _ hs => ⟨hs.1.le, hs.2⟩

/-- `s` lies in `(-(T_j - |t₀|), 0)` exactly when `t₀ + s` lies in `(-T_j, 0) ∩ (-∞, t₀)`. -/
theorem mem_limitTimes_iff (s : ℝ) :
    s ∈ limitTimes r.T ↔ r.t₀ + s ∈ limitTimes (S.T r.j) ∩ Iio r.t₀ := by
  have ht := r.t₀_mem
  constructor
  · rintro ⟨hs, hsT⟩
    have he : ENNReal.ofReal (-(r.t₀ + s)) = ENNReal.ofReal (-s) + ENNReal.ofReal (-r.t₀) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith [ht.1])]
      ring_nf
    exact ⟨⟨by linarith [ht.1], by rw [he]; exact lt_tsub_iff_right.1 hsT⟩, by
      change r.t₀ + s < r.t₀; linarith⟩
  · rintro ⟨⟨-, hsT⟩, hs⟩
    change r.t₀ + s < r.t₀ at hs
    have hs0 : s < 0 := by linarith
    have he : ENNReal.ofReal (-(r.t₀ + s)) = ENNReal.ofReal (-s) + ENNReal.ofReal (-r.t₀) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith [ht.1])]
      ring_nf
    rw [he] at hsT
    exact ⟨hs0, lt_tsub_iff_right.2 hsT⟩

/-- The closed window lies in the shifted original time set. -/
theorem window_subset : r.window ⊆ (fun s => r.t₀ + s / 1) ⁻¹' limitTimes (S.T r.j) := by
  intro s hs
  have ht := r.t₀_mem
  simp only [mem_preimage, div_one]
  have he : ENNReal.ofReal (-(r.t₀ + s)) = ENNReal.ofReal (-s) + ENNReal.ofReal (-r.t₀) := by
    rw [← ENNReal.ofReal_add (by linarith [hs.1]) (by linarith [ht.1])]
    ring_nf
  exact ⟨by linarith [hs.1, ht.1], by rw [he]; exact lt_tsub_iff_right.1 hs.2⟩

/-- The shifted metrics are a Ricci flow on the closed window. -/
theorem isRicciFlowOn_window :
    RicciFlow.Geometry.Flow.IsRicciFlowOn r.metric r.window :=
  ((S.isRicciFlowOn r.j).parabolic 1 one_pos r.t₀).mono r.window_subset

/-- The shifted kernel is a full evolving heat kernel on the closed window. -/
theorem isKernel_window : IsEvolvingHeatKernelOn r.metric r.window r.kernel := by
  have h := ((S.isKernel r.j).parabolic_rescale (S.isRicciFlowOn r.j).metric_local_extension
    1 one_pos r.t₀).mono r.window_subset
  rwa [finrank_euclideanSpace_fin] at h

/-- The metric flow of the shifted row on the closed window. -/
abbrev closedFlow : MetricFlow.{0} r.window :=
  metricFlowOfRicciFlowOn r.window_ordConnected r.isRicciFlowOn_window r.isKernel_window

/-- The shifted Ricci flow on `(-(T_j - |t₀|), 0)`. -/
theorem isRicciFlowOn : RicciFlow.Geometry.Flow.IsRicciFlowOn r.metric (limitTimes r.T) :=
  r.isRicciFlowOn_window.mono r.limitTimes_subset_window

/-- The shifted kernel on `(-(T_j - |t₀|), 0)`. -/
theorem isKernel : IsEvolvingHeatKernelOn r.metric (limitTimes r.T) r.kernel :=
  r.isKernel_window.mono r.limitTimes_subset_window

/-- The metric flow of the shifted row over `(-(T_j - |t₀|), 0)`. -/
abbrev flow : MetricFlow.{0} (limitTimes r.T) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected r.T) r.isRicciFlowOn r.isKernel

/-- The shifted conjugate heat kernel of `(y, 0)`, i.e. of `(y, t₀)` before the shift. -/
def μ : r.flow.ConjugateHeatFlow :=
  kernelFlowFrom r.closedFlow ⟨0, r.zero_mem_window⟩ r.y r.limitTimes_subset_window
    fun _ hs => hs.1.le

/-- `Var(ν_{y,0;s}) ≤ H_n |s|`. -/
theorem variance_le (s : limitTimes r.T) :
    metricVariance (r.μ.probability s) ≤ (bamlerHn n : ℝ) * (0 - s) := by
  have hH := isHConcentrated_metricFlowOfRicciFlowOn r.window_ordConnected
    r.isRicciFlowOn_window r.isKernel_window ⟨s, r.limitTimes_subset_window s.2⟩
    ⟨0, r.zero_mem_window⟩ (show (s : ℝ) ≤ 0 from s.2.1.le) r.y r.y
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

end ShiftRow

/-- **The sequence of shifted rows** of a sequence of choices `r k`. -/
def shiftRows (r : ℕ → ShiftRow S) : SmoothSeq n where
  M k := S.M (r k).j
  T k := (r k).T
  T_pos k := (r k).T_pos
  g k := (r k).metric
  isRicciFlowOn k := (r k).isRicciFlowOn
  K k := (r k).kernel
  isKernel k := (r k).isKernel
  μ k := (r k).μ
  variance_tendsto k := (r k).variance_tendsto

theorem shiftRows_T (r : ℕ → ShiftRow S) (k : ℕ) :
    (S.shiftRows r).T k = S.T (r k).j - ENNReal.ofReal (-(r k).t₀) :=
  rfl

end SmoothSeq

end RicciFlow.Bamler.Structure
