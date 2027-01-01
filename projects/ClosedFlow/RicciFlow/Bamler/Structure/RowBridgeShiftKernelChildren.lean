/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeShiftRoute
import RicciFlow.Bamler.MetricFlow.PairIntrinsicTriangle
import RicciFlow.Bamler.MetricFlow.PairRescaling

/-! # Lemma 19.1, last display, for one row: the split into two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7387): the first display (l.7384) and the last display (l.7385–7387).

`RowBridgeShiftKernelStatement` (`RowBridgeShiftRoute.lean`) bounds the `𝔽`-distance over a
subwindow `[a', b'] ⊆ [a, b]` between the slab pair `P` of a bridge row with pole `(y, t)`
(the flow `g_{i, s + t}` with the kernel `ν_{y,t; s + t}`) and the row pair `R = (g_i, μ_i)`.
We insert the time-shifted row pair `Q = R^{-t, 1}` (`MetricFlowPair.shiftRescale`, the flow
`g_{i, s + t}` with `μ_{i, s + t}`) and use the triangle inequality over `[a', b']`:

* (A) `RowShiftKernelSameFlowStatement`: `P` and `Q` live on the same shifted flow, so
  `d_𝔽(P, Q) ≤ d_{W_1}^{g_t}(μ_{i,t}, δ_y)` on every window of the slab (first display).
* (B) `RowShiftContinuityStatement`: `d_𝔽(Q, R)` over `[a, b]` is small for `t` near `0`
  (continuity of the smooth flow on a compact window); restriction to `[a', b']` does not
  increase it (`fDistanceOn_restrict_le`).

`rowBridgeShiftKernel_of_children` proves the frozen statement over (A) and (B).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child (A): the kernel step on one shifted flow** (Bamler III, arXiv:2009.03243v2,
`Lem_slight_timeshift`, first display l.7384, and the reproduction argument behind it).
For a bridge row of row `i` with pole `(y, t)` and slab `[-ε⁻¹, 0]`, and every window
`W ⊆ [-ε⁻¹, 0]`, the `𝔽`-distance over `W` between its slab pair
`P = (M_i, (g_{i,s + t}), (ν_{y,t; s + t}))` and the shifted row pair
`Q = (M_i, (g_{i,s + t}), (μ_{i,s + t}))` is at most `d_{W_1}^{g_t}(μ_{i,t}, δ_y)`.
*Why true:* by `hwin`, `t + [-ε⁻¹, 0] ⊆ (-T_i, 0)`, so both pairs are defined on all of `W`
and their flows are the same flow `g_{i, · + t}` with the same heat kernel `K_i`; the slices of
`P` are the supports of `ν_{y,t;·}` inside those of `Q`. Embed both into the slices of that
flow (`CorrespondenceSameFlow`, journal Lemma 5.14). At every `s ∈ W` (so `s ≤ 0`), with
`μ_{s+t} = ∫ ν_{x,t;s+t} dμ_t(x)` and the kernel contraction
`d_{W_1}(ν_{x,t;s+t}, ν_{x',t;s+t}) ≤ d_t(x, x')` (`wassersteinOnePrimal_kernel_le_edist`),
`d_{W_1}(ν_{y,t;s+t}, μ_{s+t}) ≤ d_{W_1}(δ_y, μ_t)`
(`wassersteinOnePrimal_conjugate_kernel_le_of_dirac`); the same contraction bounds every
kernel transport cost by the terminal coupling cost. No time is exceptional, so every
`r > d_{W_1}(μ_t, δ_y)` is admissible. The pole time `0 ∈ W` is allowed: there `P` is `δ_y`.
Nothing depends on `Y`, on `T_i` being finite, or on `W` being measurable; `W = ∅` gives `0`.
*Estimate:* 150–300 lines, mostly identifying the slab flow and the shifted row flow on
`W` as restrictions of one flow (isometry transport). -/
def RowShiftKernelSameFlowStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (t : limitTimes (L.toSmoothSeq.T i)) (y : L.toSmoothSeq.M i) (Y ε : ℝ)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hwin : Icc ((t : ℝ) - ε⁻¹) t ⊆ limitTimes (L.toSmoothSeq.T i))
    (hent : -Y ≤ pointedNashEntropy (L.g i) (L.K i) ((t : ℝ) - 1) t y) (W : Set ℝ),
    W ⊆ Icc (-ε⁻¹) 0 →
    fDistanceOn (L.bridgeRow Y i t ε hε hwin y hent).slabPair
        ((L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1) W ∅ ≤
      wassersteinOnePrimal ((L.toSmoothSeq.μ i).probability t)
        (Measure.dirac (show (L.toSmoothSeq.rowFlow i).Slice t from y)).toProbabilityMeasure

/-- **Child (B): continuity of a smooth row under small time shifts** (Bamler III,
arXiv:2009.03243v2, l.7379 "by the continuity of a smooth Ricci flow", and the last display of
`Lem_slight_timeshift`, l.7385–7387, with the shifted kernel replaced by the shifted `μ`).
For a compact window `[a, b] ⊂ (-T_i, 0)` and `δ > 0` there is `η > 0` such that for every
`t ∈ (-η, 0)` the `𝔽`-distance over `[a, b]` between the shifted row pair
`(M_i, (g_{i,s + t}), (μ_{i,s + t}))` and the row pair `(M_i, (g_{i,s}), (μ_{i,s}))` is at
most `δ`.
*Why true:* if `a > b` the window is empty and the distance is `0`. Otherwise `a > -T_i`, so
for `η ≤ η₀` with `a - η₀ > -T_i` (any `η₀` if `T_i = ∞`) both pairs are defined on `[a, b]`
and the flow is smooth on the compact `M_i × [a - η₀, b]`. Then, uniformly for
`s' ≤ s ∈ [a, b]` and `x, z ∈ M_i`, as `t → 0`:
`|d_{s + t}(x, z) - d_s(x, z)| → 0`, `d_{W_1}^{g_{s'}}(ν_{x,s + t;s' + t}, ν_{x,s;s'}) → 0`
(joint `W_1`-continuity of the kernel measures on the compact set `{s' ≤ s}`, including the
diagonal where they are `δ_x`), and `d_{W_1}^{g_s}(μ_{s + t}, μ_s) → 0` (reproduction
`μ_{s+t} = ∫ ν_{x,s;s+t} dμ_s` and `d_{W_1}(ν_{x,s;s+t}, δ_x) → 0`). Embed the slices
`(M_i, d_{s+t})` and `(M_i, d_s)` into `ℓ^∞` by Kuratowski embeddings over one dense sequence,
so the two images of a point are within twice the distortion; couple `μ_{s+t}` and `μ_s` by an
optimal coupling. Kernel costs are then bounded by
`2·distortion + sup W_1(kernels) + W_1(μ_{s+t}, μ_s) + kernel contraction`, with no
exceptional times. `Var(μ_i) → 0` and the pole play no role; only `S` is used.
*Estimate:* 300–450 lines (Kuratowski correspondence ~60, couplings ~80, the uniform smooth
continuity of distances and kernel measures the rest); if needed, split into the comparison
from uniform slice data and the smooth-flow data. -/
def RowShiftContinuityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) (a b δ : ℝ),
    Icc a b ⊆ limitTimes (S.T i) → b < 0 → 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ t : limitTimes (S.T i), -η < (t : ℝ) →
      fDistanceOn ((S.pair i).shiftRescale (t : ℝ) 1) (S.pair i) (Icc a b) ∅ ≤
        ENNReal.ofReal δ

/-- **Lemma 19.1, last display, for one row, over the children (A) and (B)** (Bamler III,
`Lem_slight_timeshift`, l.7380–7387). Take `η = min η_B (δ / 2)` with `η_B` from (B) at
`δ / 2`. Over a subwindow `[a', b']`, the triangle inequality through the shifted row pair,
(A) and the Wasserstein hypothesis bound the first leg by `δ / 2`; restriction to
`[a', b'] ⊆ [a, b]` and (B) bound the second by `δ / 2`. -/
theorem rowBridgeShiftKernel_of_children (hA : RowShiftKernelSameFlowStatement)
    (hB : RowShiftContinuityStatement) : RowBridgeShiftKernelStatement := by
  intro n _ Y₀ τ₀ Tinf L i a b δ hab hb hδ
  obtain ⟨η, hη, hηB⟩ := hB L.toSmoothSeq i a b (δ / 2) hab hb (half_pos hδ)
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), ?_⟩
  intro t y ht hW a' b' Y ε hε hwin hent ha' hb' hεa'
  have hslab : Icc a' b' ⊆ Icc (-ε⁻¹) 0 := fun s hs => ⟨hεa'.trans hs.1, by linarith [hs.2]⟩
  have h1 : Icc a' b' ⊆ Icc (L.bridgeRow Y i t ε hε hwin y hent).shiftStart 0 := by
    have hst : (L.bridgeRow Y i t ε hε hwin y hent).shiftStart = -ε⁻¹ := by
      change splittingStart 0 ε 1 = -ε⁻¹
      simp [splittingStart]
    rw [hst]
    exact hslab
  have h2 : Icc a' b' ⊆ parabolicTimes (limitTimes (L.toSmoothSeq.T i)) (1 : ℝ≥0)
      (-(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) := by
    intro s hs
    rw [Bamler.MetricFlow.mem_parabolicTimes]
    have hs' : (s - -(((1 : ℝ≥0) : ℝ) ^ 2 * (t : ℝ))) / ((1 : ℝ≥0) : ℝ) ^ 2 = s + t := by
      simp
    rw [hs']
    exact hwin ⟨by linarith [(hslab hs).1], by linarith [(hslab hs).2]⟩
  have h3 : Icc a' b' ⊆ limitTimes (L.toSmoothSeq.T i) := fun s hs =>
    hab ⟨ha'.trans hs.1, hs.2.trans hb'⟩
  have htri : fDistanceOn (L.bridgeRow Y i t ε hε hwin y hent).slabPair
      (L.toSmoothSeq.pair i) (Icc a' b') ∅ ≤
      fDistanceOn (L.bridgeRow Y i t ε hε hwin y hent).slabPair
          ((L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1) (Icc a' b') ∅ +
        fDistanceOn ((L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1)
          (L.toSmoothSeq.pair i) (Icc a' b') ∅ := by
    rw [← fDistance_restrict_eq_fDistanceOn h1 h3, ← fDistance_restrict_eq_fDistanceOn h1 h2,
      ← fDistance_restrict_eq_fDistanceOn h2 h3]
    exact fDistance_triangle _ _ _ _
  have hAle := (hA L i t y Y ε hε hwin hent (Icc a' b') hslab).trans
    (hW.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hBle : fDistanceOn ((L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1)
      (L.toSmoothSeq.pair i) (Icc a' b') ∅ ≤ ENNReal.ofReal (δ / 2) := by
    have h := fDistanceOn_restrict_le (P := (L.toSmoothSeq.pair i).shiftRescale (t : ℝ) 1)
      (Q := L.toSmoothSeq.pair i) (Icc_subset_Icc ha' hb')
      measurableSet_Icc.nullMeasurableSet ∅
    rw [empty_inter] at h
    exact h.trans (hηB t ((neg_le_neg (min_le_left _ _)).trans_lt ht))
  refine htri.trans ((add_le_add hAle hBle).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

end RicciFlow.Bamler.Structure
