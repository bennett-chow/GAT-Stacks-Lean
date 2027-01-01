/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BoxParabolicRescale
import RicciFlow.Bamler.Structure.MetricFlowRescaleFutureContinuousCore
import RicciFlow.Bamler.MetricFlow.FutureContinuityRestrict

/-! # Split of (R1): the parabolically rescaled noncollapsed limit setting exists

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671);
Bamler II, arXiv:2003.07708v2, the parabolic rescaling of metric flows (Lemma 3.4) and the
scaling law of the `𝔽`-distance (proved here as `Correspondence.fDistanceWithin_parabolicRescale`,
`PairRescalingDistance.lean`).

`NoncollapsedRFLimitRescaleExistsStatement n` (`BoxParabolicRescale.lean`, child (R1) of the shared
rescaling) asks, for `λ > 0`, for a setting `L'` with lifespans `λ² T_∞`, scale `λ² τ₀` and the same
`Y₀`, together with a `ParabolicRescaleIdentification L L' λ`. This file closes it over three
children, split by field group of `NoncollapsedRFLimit`:

* (R1-a) `SmoothSeqParabolicRescaleStatement n`: the rows `g'_{i,t} = λ² g_{i, λ⁻² t}` form a
  `SmoothSeq` with lifespans `λ² T_i`, the same row Nash entropies at `λ² τ`, and row pairs
  parabolically identified (flow isometry and conjugate-flow match) with the rescaled row pairs.
* (R1-b) `LimitPairParabolicRescaleStatement`: a fully defined, future continuous,
  `H`-concentrated pair over `(-T_∞, 0)` has such a pair over `(-λ² T_∞, 0)` parabolically
  identified with it (the limit and the conjugate-flow match).
* (R1-c) `NoncollapsedRFLimitRescaleConvergesStatement n`: rows and limit identified with the
  rescaled rows and limit converge on compact time-intervals within some correspondence.

The glue `noncollapsedRFLimitRescaleExists_of_children` assembles `L'` field by field: lifespans
and their limit from (R1-a), noncollapsing (2.13) at `λ² τ₀` from the row Nash identity, the limit
pair and the identification from (R1-b), and the correspondence from (R1-c).

(R1-b) is proved here (`limitPairParabolicRescale`), so
`noncollapsedRFLimitRescaleExists_of_rows_converges` closes (R1) over (R1-a) and (R1-c) only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## A pair-level parabolic identification -/

/-- **A parabolic identification of a pair `Q` with a pair `P` at scale `λ`**: the times of `Q`
lie in those of `P.parabolicRescale λ 0`, and a flow isometry over `Q.times` from `Q.flow` to the
rescaled flow of `P` carries the conjugate heat flow of `Q` to the rescaled one of `P`. This is
`ParabolicRescaleIdentification` with arbitrary pairs in place of the two limits. -/
structure PairParabolicIdent {I I' : Set ℝ} (Q : MetricFlowPair.{0} I') (P : MetricFlowPair.{0} I)
    (lam : ℝ≥0) [NeZero lam] where
  /-- `Q.times ⊆ λ² P.times`. -/
  subset_rescale : Q.times ⊆ (P.parabolicRescale lam 0).times
  /-- The flow isometry over `Q.times`. -/
  iso : FlowIsometryOver Q.flow (P.parabolicRescale lam 0).flow subset_rfl subset_rescale
  /-- It carries the conjugate heat flow of `Q` to the rescaled one of `P`. -/
  map_probability : ∀ t : Q.times,
    ((Q.conjugate.probability t : Measure (Q.flow.Slice t)).map (iso.slice t)) =
      ((P.parabolicRescale lam 0).conjugate.probability ⟨t, subset_rescale t.2⟩ :
        Measure ((P.parabolicRescale lam 0).flow.Slice ⟨t, subset_rescale t.2⟩))

/-- A pair-level identification of the limits is a `ParabolicRescaleIdentification`. -/
def PairParabolicIdent.toParabolicRescaleIdentification {n : ℕ} [NeZero n] {Y₀ τ₀ Y₀' τ₀' : ℝ}
    {Tinf Tinf' : ℝ≥0∞} {L : NoncollapsedRFLimit n Y₀ τ₀ Tinf}
    {L' : NoncollapsedRFLimit n Y₀' τ₀' Tinf'} {lam : ℝ≥0} [NeZero lam]
    (ι : PairParabolicIdent L'.limit L.limit lam) : ParabolicRescaleIdentification L L' lam :=
  ⟨ι.subset_rescale, ι.iso, ι.map_probability⟩

/-! ## The children -/

/-- **Child (R1-a): parabolic rescaling of the rows.** For `λ > 0` every row sequence `S` has a
rescaled row sequence `S'` on the same manifolds with
(1) lifespans `T'_i = λ² T_i`;
(2) `𝒩'_{(μ'_{i,t})}(λ² τ) = 𝒩_{(μ_{i,t})}(τ)` for every `τ` (both junk `0` off `(0, T_i)`);
(3) the row pair of `S'_i` parabolically identified with the rescaled row pair of `S_i`.

In TeX: $g'_{i,t} = \lambda^2 g_{i,\lambda^{-2}t}$ on $(-\lambda^2T_i,0)$,
$K'_i(x,t;y,s) = \lambda^{-n}K_i(x,\lambda^{-2}t;y,\lambda^{-2}s)$,
$\mu'_{i,t} = \mu_{i,\lambda^{-2}t}$.

*Why true:* `g' = rescaledMetricFamily (S.g i) λ² _ 0` is a Ricci flow on `(-λ² T_i, 0)`
(`IsRicciFlowOn.parabolic`, as in `SmoothSeq.ShiftRow.isRicciFlowOn_window` at scale `1`), and
`K' = rescaledKernel n (S.K i) λ² 0` is its full evolving heat kernel
(`IsEvolvingHeatKernelOn.parabolic_rescale`). The slice of the metric flow of `g'` at `t` is `M_i`
with `d_{g'_t} = λ d_{g_{λ⁻² t}}`, i.e. the slice of `(metricFlowOfRicciFlowOn g K)^{λ,0}` at `t`,
with kernels `K' dg'_s = K dg_{λ⁻² s}` (`dg'_s = λⁿ dg_{λ⁻² s}`); this flow isometry (identity on
points) carries `μ.parabolicRescale` to a conjugate heat flow `μ'` with `μ'_{i,t} = μ_{i,λ⁻² t}` as
measures on `M_i`, with the same supports, which gives (3) on the support pairs. `Var(μ'_{i,t}) =
λ² Var(μ_{i,λ⁻² t}) → 0`. (1) is by definition, `(-λ² T_i, 0) = λ² (-T_i, 0)`. (2): at `λ² τ` the
reproduction integral is `λ^{-n}` times the one at `τ` and
`-log(λ^{-n} v) - (n/2) log(4π λ² τ) = -log v - (n/2) log(4π τ)`, integrated against
`μ'_{i,-λ²τ} = μ_{i,-τ}`; the domain conditions agree since `ofReal(λ² s) < ofReal(λ²) T_i ↔
ofReal s < T_i`.
*Natural sub-split:* (a1) the metric flow of the rescaled Ricci flow is flow isometric (identity on
points) to the parabolic rescaling of the original metric flow; (a2) the conjugate flows, variance
and (3) through (a1); (a3) the Nash identity (2). *Size:* 300–450 lines. -/
def SmoothSeqParabolicRescaleStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam], ∃ S' : SmoothSeq n,
    (∀ i, S'.T i = ENNReal.ofReal ((lam : ℝ) ^ 2) * S.T i) ∧
    (∀ i (τ : ℝ), S'.rowNash i ((lam : ℝ) ^ 2 * τ) = S.rowNash i τ) ∧
    ∀ i, Nonempty (PairParabolicIdent (S'.pair i) (S.pair i) lam)

/-- **Child (R1-b): the rescaled limit pair.** For `λ > 0`, a pair `P` over `(-T_∞, 0)` that is
fully defined there, future continuous and `H`-concentrated has a pair `Q` over `(-λ² T_∞, 0)`,
fully defined there, future continuous, `H`-concentrated, and parabolically identified with `P`
(including the conjugate-flow match).

*Why true:* `Q = (P.parabolicRescale λ 0).restrict h` with
`h : (-λ² T_∞, 0) ⊆ parabolicTimes (-T_∞, 0) λ 0` (in fact equal). `Q` is fully defined since `P`
is; future continuity by `IsFutureContinuous.parabolicRescale` and restriction;
`H`-concentration by `isHConcentrated_parabolicRescale_iff` and `IsHConcentrated.restrict` (as in
`NoncollapsedRFLimit.shiftPastPair_isHConcentrated` at scale `1`). The identification:
`Q.times = (-λ² T_∞, 0) ∩ λ² P.times ⊆ λ² P.times`, the flow isometry is the identity of the
twice-restricted flow, and the conjugate flow of `Q` is the restriction of the rescaled one, so the
match is the identity. *Size:* 40–80 lines. -/
def LimitPairParabolicRescaleStatement : Prop :=
  ∀ (Tinf : ℝ≥0∞) (P : MetricFlowPair.{0} (limitTimes Tinf)) (H lam : ℝ≥0) [NeZero lam],
    P.IsFullyDefinedOn (limitTimes Tinf) → P.flow.IsFutureContinuous →
    P.flow.IsHConcentrated H →
    ∃ Q : MetricFlowPair.{0} (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)),
      Q.IsFullyDefinedOn (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)) ∧
      Q.flow.IsFutureContinuous ∧ Q.flow.IsHConcentrated H ∧
      Nonempty (PairParabolicIdent Q P lam)

/-- **Child (R1-c): `𝔽`-convergence of the rescaled setting** (Bamler II invariance: rescaling and
flow isometries preserve `𝔽`-convergence within correspondences). Let `L` be a noncollapsed limit
setting and `λ > 0`; let `S'` be rows with lifespans `λ² T_i` whose row pairs are parabolically
identified with those of `L`, and `Q` a pair over `(-λ² T_∞, 0)`, fully defined there and
parabolically identified with `L.limit`. Then the family `(S'_i)_i ∪ {Q}` converges on compact
time-intervals within some correspondence, for some time-wise set `J'`.

*Why true:* the times of `S'.pair i` are `(-λ² T_i, 0) = λ² (-T_i, 0)` and those of `Q` are
`(-λ² T_∞, 0) = λ² (-T_∞, 0)`, so the identifications are flow isometries onto the whole rescaled
pairs, carrying the conjugate flows. The rescaled family `(pairFamily L.toSmoothSeq T_∞ L.limit
o).parabolicRescale λ 0` converges within `L.C.parabolicRescale λ 0` retaining `λ² J` on compact
intervals: `[a, b] ⊆ (-λ² T_∞, 0)` iff `[λ⁻² a, λ⁻² b] ⊆ (-T_∞, 0)`, eventual inclusion likewise,
and the within-distance on `[a, b]` is `λ` times the original one on `[λ⁻² a, λ⁻² b]`
(`Correspondence.fDistanceWithin_parabolicRescale` after commuting the time restriction with the
rescaling), which tends to `0`. Composing every embedding of the rescaled correspondence with the
slice isometries of the identifications gives a correspondence of `(S'_i)_i ∪ {Q}` with the same
admissible comparisons and costs (the couplings are transported by the slice isometries, which
carry the conjugate flows and the kernels), over the ambient set `(-λ² T_∞, 0)` (equal to
`λ² (-T_∞, 0)`). *Size:* 200–300 lines. -/
def NoncollapsedRFLimitRescaleConvergesStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (lam : ℝ≥0) [NeZero lam]
    (S' : SmoothSeq n)
    (Q : MetricFlowPair.{0} (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf))),
    (∀ i, S'.T i = ENNReal.ofReal ((lam : ℝ) ^ 2) * L.toSmoothSeq.T i) →
    (∀ i, Nonempty (PairParabolicIdent (S'.pair i) (L.toSmoothSeq.pair i) lam)) →
    Q.IsFullyDefinedOn (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf)) →
    Nonempty (PairParabolicIdent Q L.limit lam) →
    ∃ (C' : MetricFlow.Correspondence.{0, 0}
        (fun o => (pairFamily S' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) Q o).flow)
        (limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf))) (J' : Set ℝ),
      ConvergesWithinOnCompacts (pairFamily S' (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) Q) C' J'

/-! ## Child (R1-b) is proved -/

/-- `(-λ² T_∞, 0) ⊆ λ² (-T_∞, 0)`. -/
theorem limitTimes_ofReal_sq_mul_subset (Tinf : ℝ≥0∞) (lam : ℝ≥0) [NeZero lam] :
    limitTimes (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) ⊆
      parabolicTimes (limitTimes Tinf) lam 0 := by
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  have hc : ENNReal.ofReal ((lam : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlam2).ne'
  rintro t ⟨ht0, htT⟩
  rw [mem_parabolicTimes, sub_zero]
  refine ⟨div_neg_of_neg_of_pos ht0 hlam2, ?_⟩
  have he : ENNReal.ofReal (-t) =
      ENNReal.ofReal ((lam : ℝ) ^ 2) * ENNReal.ofReal (-(t / (lam : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_mul hlam2.le, mul_neg, mul_div_cancel₀ t hlam2.ne']
  rw [he] at htT
  exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).mp htT

/-- **Child (R1-b) holds**: `Q = (P.parabolicRescale λ 0).restrict _`, identified with the
rescaled pair by the identity of every slice. -/
theorem limitPairParabolicRescale : LimitPairParabolicRescaleStatement := by
  intro Tinf P H lam _ hdef hfc hH
  have hsub := limitTimes_ofReal_sq_mul_subset Tinf lam
  refine ⟨(P.parabolicRescale lam 0).restrict hsub,
    fun t ht => ⟨ht, parabolicTimes_mono hdef (hsub ht)⟩,
    fun t => IsFutureContinuousAt.restrict _ inter_subset_right t
      (IsFutureContinuous.parabolicRescale (c := lam) (t₀ := 0) hfc _),
    IsHConcentrated.restrict _ ((isHConcentrated_parabolicRescale_iff P.flow lam 0 H).2 hH)
      inter_subset_right,
    ⟨⟨inter_subset_right, ⟨fun _ => IsometryEquiv.refl _, ?_⟩, ?_⟩⟩⟩
  · intro s t hst x
    change ((P.flow.parabolicRescale lam 0).kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst x).map id = _
    rw [Measure.map_id]
    rfl
  · intro t
    change ((P.parabolicRescale lam 0).conjugate.probability ⟨t, t.2.2⟩ :
      Measure ((P.parabolicRescale lam 0).flow.Slice ⟨t, t.2.2⟩)).map id = _
    rw [Measure.map_id]

/-! ## The glue -/

/-- **(R1) over its children (R1-a), (R1-b), (R1-c).** The rows, lifespans and noncollapsing of
`L'` come from (R1-a), the limit pair and the identification from (R1-b), the correspondence from
(R1-c). -/
theorem noncollapsedRFLimitRescaleExists_of_children {n : ℕ} [NeZero n]
    (hrows : SmoothSeqParabolicRescaleStatement n)
    (hlim : LimitPairParabolicRescaleStatement)
    (hconv : NoncollapsedRFLimitRescaleConvergesStatement n) :
    NoncollapsedRFLimitRescaleExistsStatement n := by
  intro Y₀ τ₀ Tinf L lam _
  have hlam : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne lam))
  have hlam2 : 0 < (lam : ℝ) ^ 2 := by positivity
  have hc : ENNReal.ofReal ((lam : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hlam2).ne'
  obtain ⟨S', hT, hN, hid⟩ := hrows L.toSmoothSeq lam
  obtain ⟨Q, hQdef, hQfc, hQH, hι⟩ :=
    hlim Tinf L.limit (bamlerHn n) lam L.fullyDefined L.futureContinuous L.hConcentrated
  obtain ⟨C', J', hC'⟩ := hconv Y₀ τ₀ Tinf L lam S' Q hT hid hQdef hι
  let L' : NoncollapsedRFLimit n Y₀ ((lam : ℝ) ^ 2 * τ₀)
      (ENNReal.ofReal ((lam : ℝ) ^ 2) * Tinf) :=
    { toSmoothSeq := S'
      Tinf_pos := ENNReal.mul_pos hc L.Tinf_pos.ne'
      T_tendsto := (ENNReal.Tendsto.const_mul L.T_tendsto (Or.inr ENNReal.ofReal_ne_top)).congr
        fun i => (hT i).symm
      limit := Q
      fullyDefined := hQdef
      futureContinuous := hQfc
      hConcentrated := hQH
      C := C'
      J := J'
      converges := hC'
      τ₀_pos := mul_pos hlam2 L.τ₀_pos
      τ₀_lt := fun i => by
        rw [hT i, ENNReal.ofReal_mul hlam2.le]
        exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).mpr (L.τ₀_lt i)
      noncollapsed := fun i => by
        rw [hN i τ₀]
        exact L.noncollapsed i }
  obtain ⟨ι⟩ := hι
  exact ⟨L', ⟨PairParabolicIdent.toParabolicRescaleIdentification (L' := L') ι⟩⟩

/-- **(R1) over the two open children (R1-a) rows and (R1-c) convergence**, (R1-b) being proved. -/
theorem noncollapsedRFLimitRescaleExists_of_rows_converges {n : ℕ} [NeZero n]
    (hrows : SmoothSeqParabolicRescaleStatement n)
    (hconv : NoncollapsedRFLimitRescaleConvergesStatement n) :
    NoncollapsedRFLimitRescaleExistsStatement n :=
  noncollapsedRFLimitRescaleExists_of_children hrows limitPairParabolicRescale hconv

end RicciFlow.Bamler.Structure
