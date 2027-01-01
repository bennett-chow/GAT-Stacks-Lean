/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxThm25
import RicciFlow.Bamler.Structure.NashEntropyConvergence
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Theorem 15.45(b), intrinsic form, in the setting of Subsection 2.3

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (b)
(l.5245–5256, proof l.5304: "follows from Assertion (a) combined with Lemma 15.16, [Bamler II,
existence of converging sequences] and [Bamler I, ε-regularity]"), in the setting of
Subsection 2.3 by `Thm_more_general_F_limit` (l.666–671), along the given sequence.

`Box211EpsRegularityStatement n` is the shape of Lane B's `Thm1545bIntrinsicStatement`, over the
rows `(L.g i, L.K i)` of a `NoncollapsedRFLimit` (whose rows are support pairs of general
conjugate heat flows, not `NashSupportRow`s), with the conclusion `x ∈ R*` and `x ∈ ℛ` (the
neighbourhood clause of `Lem_tdrrm` (g) is not stated: box #4 does not use it).

`box211EpsRegularity_of_children` proves it over the two box #3 children that make up
Theorem 15.45(a) in this setting, `Box210RowNashStatement` and
`Box210IntrinsicConvergenceStatement`. The rest is proved: with `ε` of Bamler I, Theorem 10.2
(`exists_entropy_regularity_scale_model`) and `ε₀ = ε/2`, a converging sequence `x_k → x`
(`exists_pointConvergesWithin_of_full_times`) has `𝒩_{x_k}(r²) > -ε` eventually, so
`r_Rm(x_k) ≥ ε r`; Lane C's row charts (`exists_rowRegularChart`) and
`isSmoothAt_of_eventually_chart_bounds` give `x ∈ R*` (`Cl_rrm_RRstar_conv` (a)), and
`lemma923_chart_uniform_bounded` gives `x ∈ ℛ`. No subsequence is taken.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Theorem 15.45(b), intrinsic form, in the Subsection 2.3 setting** (Bamler III,
`Thm_NN_in_limit` (b), TeX l.5245–5256, proof l.5304; along the given sequence by
`Cor_RRstar_RR`, l.5264; in the Subsection 2.3 setting by `Thm_more_general_F_limit`,
l.666–671). The shape is that of `Thm1545bIntrinsicStatement`, over the rows `(L.g i, L.K i)` of
`L` (no `NashSupportRow`), and with only the clauses `x ∈ R*`, `x ∈ ℛ` of its conclusion. There
is `ε₀ > 0`, depending only on `n` (through Bamler I, Theorem 10.2), such that for every `L` in
the Subsection 2.3 setting, every limit point `x ∈ 𝒳_t` and `r > 0` with `t - r²` a limit time
(equivalently `[t - r², t] ⊆ (-T_∞, 0)`) and `ν_{x; t - r²}(𝒮*) = 0`
(`eq_dnu_SS_0_condition`), `𝒩_x(r²) ≥ -ε₀` implies `x ∈ R*` and `x ∈ ℛ`. Every limit point is
below a later limit time, since `(-T_∞, 0)` has no greatest element. Proved over the two
children of Theorem 15.45(a) in `box211EpsRegularity_of_children`. -/
def Box211EpsRegularityStatement (n : ℕ) [NeZero n] : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times) (x : L.flow.Slice t) (r : ℝ), 0 < r →
    ∀ hbase : (t : ℝ) - r ^ 2 ∈ L.limit.times,
      L.flow.kernel ⟨_, hbase⟩ t (sub_le_self _ (sq_nonneg r)) x
          {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -ε₀ ≤ L.nash t x (r ^ 2) →
      (⟨t, x⟩ : L.flow.SpaceTime) ∈
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' ∧
        (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart

/-- **Theorem 15.45(b), intrinsic form, in the Subsection 2.3 setting, over Theorem 15.45(a)**
(the box #3 children `Box210RowNashStatement`, `Box210IntrinsicConvergenceStatement`). -/
theorem box211EpsRegularity_of_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (n : ℕ) [NeZero n] :
    Box211EpsRegularityStatement n := by
  obtain ⟨ε, hε, -, hmod⟩ :=
    exists_entropy_regularity_scale_model.{0} (E := EuclideanSpace ℝ (Fin n))
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro Y₀ τ₀ Tinf L hS hIn
  have key : ∀ (z : L.flow.SpaceTime) (r : ℝ) (hr : 0 < r)
      (hbase : (z.time : ℝ) - r ^ 2 ∈ L.limit.times),
      L.flow.kernel ⟨_, hbase⟩ z.time (sub_le_self _ (sq_nonneg r)) z.point
          {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      -(ε / 2) ≤ L.nash z.time z.point (r ^ 2) →
      z ∈ smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible' := by
    intro z r hr hbase hnull hN
    obtain ⟨X, rfl, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
      (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
      (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated z
    have hlimk := hlim L hS hIn (fun o => (X o).time) (fun o => (X o).point) hconv (r ^ 2)
      (pow_pos hr 2) hbase hnull
    have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
      ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
    have hlt : -ε < L.nash (X none).time (X none).point (r ^ 2) := by linarith
    have htL : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
    have ht0 : ((X none).time : ℝ) < 0 := htL.1
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
    let ρ : ℝ := min (ε * r / (2 * n)) (min r (min 1 (-((X none).time : ℝ) / 2)))
    have hρ : 0 < ρ := lt_min (by positivity) (lt_min hr (lt_min one_pos (by linarith)))
    have hρ1 : ρ ≤ ε * r / (2 * n) := min_le_left _ _
    have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
    have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ3 : ρ ≤ -((X none).time : ℝ) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hρsq : ρ ^ 2 < -((X none).time : ℝ) := by nlinarith
    have hnρ : (n : ℝ) * ρ < ε * r := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hρ1
      nlinarith [mul_pos hε hr]
    refine isSmoothAt_of_eventually_chart_bounds X hconv (limitTimes_exists_gt htL) hρ
      (by have := noncollapseVolumeConstant_pos n; positivity : (0 : ℝ) <
        noncollapseVolumeConstant n * Real.exp (-ε) * (ρ / 2) ^ n) ?_
    filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r),
      hlimk.eventually (lt_mem_nhds hlt), hTt.eventually (eventually_lt_nhds
        (show ((X none).time : ℝ) < -ρ ^ 2 by linarith))] with k hk hkN hk2
    have hrowk := hrow L k (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2
    have hlow : ((X (some k)).time : ℝ) - r ^ 2 ∈ limitTimes (L.toSmoothSeq.T k) :=
      (L.pairs (some k)).subset hk.1
    have htk : ((X (some k)).time : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) :=
      (L.pairs (some k)).subset (X (some k)).time.2
    have hslab : Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆
        limitTimes (L.toSmoothSeq.T k) :=
      (limitTimes_ordConnected _).out hlow htk
    have hNk : -ε ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - r ^ 2)
        (X (some k)).time (L.rowPoint k (X (some k))) := by
      have := hkN.le
      rw [hrowk] at this
      exact this
    have hrad : ENNReal.ofReal (ε * r) ≤ L.rowRadius k (X (some k)) :=
      hmod (L.toSmoothSeq.M k) (L.rowTimeInterval k) (L.rowSolution k)
        (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k) (L.K k)
        (L.toSmoothSeq.isKernel k) _ _ r hr hslab hNk
    have hcurv : ENNReal.ofReal ((n : ℝ) * ρ) < L.rowRadius k (X (some k)) :=
      ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hr)).2 hnρ).trans_le hrad
    have hwin : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
        limitTimes (L.toSmoothSeq.T k) := by
      intro y hy
      have hρr2 : ρ ^ 2 ≤ r ^ 2 := by nlinarith
      refine ⟨by linarith [hy.2], ?_⟩
      exact (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hlow.2
    exact L.exists_rowRegularChart k (X (some k)) hρ (by linarith) hcurv hslab hwin hNk
  intro t x r hr hbase hnull hN
  have hsm := key ⟨t, x⟩ r hr hbase hnull (le_trans (by linarith) hN)
  refine ⟨hsm, ?_⟩
  have htL : (t : ℝ) ∈ limitTimes Tinf := L.limit.subset t.2
  exact (lemma923_chart_uniform_bounded hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' _ hsm (limitTimes_exists_gt htL)).1

end RicciFlow.Bamler.Structure
