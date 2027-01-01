/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitRescaleConvergesProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftTransferRows

/-! # Split of (R1-a): the parabolically rescaled rows (J379)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671);
Bamler II, arXiv:2003.07708v2, Lemma 3.4 (parabolic rescaling of metric flows).

`SmoothSeqParabolicRescaleStatement n` (`NoncollapsedRFLimitRescaleExistsSplit.lean`, child
(R1-a) of (R1)) asks, for `λ > 0`, for rows `g'_{i,t} = λ² g_{i, λ⁻² t}` over `(-λ² T_i, 0)` with
the same row Nash entropies at `λ² τ` and row pairs parabolically identified with the rescaled
row pairs. This file:

* (a1) proves the smooth part: `ParabolicRescaleRow.metric` (`rescaledMetricFamily` at scale
  `λ²`, origin `0`) is a Ricci flow on `(-λ² T_i, 0)`
  (`ParabolicRescaleRow.isRicciFlowOn_rescaled`, from `IsRicciFlowOn.parabolic`) and
  `ParabolicRescaleRow.kernel = rescaledKernel n K_i λ² 0` is its full evolving heat kernel
  (`ParabolicRescaleRow.isKernel_rescaled`, from `IsEvolvingHeatKernelOn.parabolic_rescale`);
  `ParabolicRescaleRow.seq` assembles the `SmoothSeq` once conjugate heat flows `μ'_i` with
  vanishing terminal variance are given;
* states two children:
  - (a2) `RowConjugateParabolicRescaleStatement n`: a conjugate heat flow `μ'_i` on the metric flow
    of `g'_i` with `Var(μ'_{i,t}) → 0`, integrating every function as `μ_{i, λ⁻² t}`
    (`ParabolicRescaleRow.IntegralMatch`), whose support pair is parabolically identified with
    the rescaled row pair;
  - (a3) `RowNashParabolicRescaleStatement n`: for conjugate heat flows with `IntegralMatch`, the
    row Nash entropy at `λ² τ` is the original one at `τ`;
* proves `smoothSeqParabolicRescale_of_children` ((R1-a) over (a2), (a3)) and
  `noncollapsedRFLimitRescaleExists_of_rowChildren` ((R1) over (a2), (a3), through J380's
  `noncollapsedRFLimitRescaleExists_of_rows`, (R1-b) and (R1-c) being proved).

No route through hstar, `NashTransferCoreStatement'`, `NashRowOriginalRadius*`, `Lem_tdrrm`(g),
SC / FX inputs or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

namespace SmoothSeq.ParabolicRescaleRow

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- The rescaled metrics `g'_t = λ² g_{i, λ⁻² t}`. -/
abbrev metric : ℝ → SmoothRiemannianMetric (𝓡 n) (S.M i) :=
  rescaledMetricFamily (S.g i) ((lam : ℝ) ^ 2) sq_scale_pos 0

/-- The rescaled kernel `K'(x, t; y, s) = λ^{-n} K_i(x, λ⁻² t; y, λ⁻² s)`. -/
abbrev kernel : KernelFunction (S.M i) :=
  rescaledKernel n (S.K i) ((lam : ℝ) ^ 2) 0

/-- The rescaled lifespan `λ² T_i`. -/
def lifespan : ℝ≥0∞ := ENNReal.ofReal ((lam : ℝ) ^ 2) * S.T i

theorem lifespan_pos : 0 < lifespan S lam i :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr sq_scale_pos).ne' (S.T_pos i).ne'

/-- `t ∈ (-λ² T_i, 0)` gives `λ⁻² t ∈ (-T_i, 0)`. -/
theorem div_mem {t : ℝ} (ht : t ∈ limitTimes (lifespan S lam i)) :
    t / (lam : ℝ) ^ 2 ∈ limitTimes (S.T i) := by
  have h := limitTimes_ofReal_sq_mul_subset (S.T i) lam ht
  rwa [mem_parabolicTimes, sub_zero] at h

/-- `(-λ² T_i, 0)` lies in the parabolic preimage of `(-T_i, 0)`. -/
theorem limitTimes_subset :
    limitTimes (lifespan S lam i) ⊆ (fun s => 0 + s / (lam : ℝ) ^ 2) ⁻¹' limitTimes (S.T i) := by
  intro s hs
  simpa only [mem_preimage, zero_add] using div_mem S lam i hs

/-- **(a1)** The rescaled metrics are a Ricci flow on `(-λ² T_i, 0)`. -/
theorem isRicciFlowOn_rescaled :
    RicciFlow.Geometry.Flow.IsRicciFlowOn (metric S lam i) (limitTimes (lifespan S lam i)) :=
  ((S.isRicciFlowOn i).parabolic _ sq_scale_pos 0).mono (limitTimes_subset S lam i)

/-- **(a1)** The rescaled kernel is a full evolving heat kernel on `(-λ² T_i, 0)`. -/
theorem isKernel_rescaled :
    IsEvolvingHeatKernelOn (metric S lam i) (limitTimes (lifespan S lam i)) (kernel S lam i) := by
  have h := ((S.isKernel i).parabolic_rescale (S.isRicciFlowOn i).metric_local_extension
    _ sq_scale_pos 0).mono (limitTimes_subset S lam i)
  rwa [finrank_euclideanSpace_fin] at h

/-- The metric flow of the rescaled row over `(-λ² T_i, 0)`. -/
abbrev flow : MetricFlow.{0} (limitTimes (lifespan S lam i)) :=
  metricFlowOfRicciFlowOn (limitTimes_ordConnected _) (isRicciFlowOn_rescaled S lam i)
    (isKernel_rescaled S lam i)

/-- **The rescaled rows**, for given conjugate heat flows `μ'_i` of the rescaled metric flows
with `lim_{t ↗ 0} Var(μ'_{i,t}) = 0`. -/
def seq (μ' : ∀ i, (flow S lam i).ConjugateHeatFlow)
    (hvar : ∀ i, Tendsto (fun t => metricVariance ((μ' i).probability t))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0)) : SmoothSeq n where
  M := S.M
  T := lifespan S lam
  T_pos := lifespan_pos S lam
  g := metric S lam
  isRicciFlowOn := isRicciFlowOn_rescaled S lam
  K := kernel S lam
  isKernel := isKernel_rescaled S lam
  μ := μ'
  variance_tendsto := hvar

/-- **`μ'_t` integrates like `μ_{i, λ⁻² t}`**: for every `t ∈ (-λ² T_i, 0)` and every function `f`
on `M_i`, `∫ f dμ'_t = ∫ f dμ_{i, λ⁻² t}` (the two slices are `M_i` with the distances of
`g'_t = λ² g_{i, λ⁻² t}` and of `g_{i, λ⁻² t}`, which have the same Borel sets). -/
def IntegralMatch (μ' : (flow S lam i).ConjugateHeatFlow) : Prop :=
  ∀ (t : limitTimes (lifespan S lam i)) (f : S.M i → ℝ),
    ∫ x : (flow S lam i).Slice t, f x ∂(μ'.probability t : Measure _) =
      ∫ x : (S.rowFlow i).Slice ⟨(t : ℝ) / (lam : ℝ) ^ 2, div_mem S lam i t.2⟩, f x
        ∂((S.μ i).probability ⟨(t : ℝ) / (lam : ℝ) ^ 2, div_mem S lam i t.2⟩ : Measure _)

end SmoothSeq.ParabolicRescaleRow

open SmoothSeq.ParabolicRescaleRow

/-- **Child (a2) of (R1-a): the rescaled conjugate heat flow of a row.** For `λ > 0` and a row `i`
of `S`, the metric flow of `g'_t = λ² g_{i, λ⁻² t}` over `(-λ² T_i, 0)` carries a conjugate heat
flow `μ'` with (1) `lim_{t ↗ 0} Var(μ'_t) = 0`, (2) `∫ f dμ'_t = ∫ f dμ_{i, λ⁻² t}` for all `f`,
(3) its support pair parabolically identified with the rescaled row pair `(S.pair i)^{λ, 0}`.

In TeX: $\mu'_t = \mu_{i,\lambda^{-2}t}$ as measures on $M_i$;
$d_{g'_t} = \lambda\, d_{g_{i,\lambda^{-2}t}}$; $K'\,dg'_s = K_i\,dg_{i,\lambda^{-2}s}$.

*Why true:* the identity of `M_i` is a homeomorphism `(M_i, d_{g'_t}) → (M_i, d_{g_{λ⁻² t}})`
(`d_{λ² g} = λ d_g`, `edistOf_scale`), so `μ'_t := μ_{i, λ⁻² t}` (pushed along it) is a Borel
probability measure with the same integrals (2) and the same support. The backward kernels of the
rescaled flow are `K'(·, t; ·, s) dg'_s = λ^{-n} K_i(·, λ⁻² t; ·, λ⁻² s) λⁿ dg_{i, λ⁻² s}`, i.e.
the original kernels at `(λ⁻² t, λ⁻² s)` (`metricFlowOfRicciFlowOn_kernel`,
`conjugateKernelMeasure`, `dvol_{λ² g} = λⁿ dvol_g`), so `μ'` reproduces. (3): the same identity
of points restricted to the supports is a flow isometry onto
`(μ_i.restrictSupport)^{λ, 0}` (slices `ScaledMetric λ (supp μ_{i, λ⁻² t})`), carrying the kernels
by the kernel identity and `μ'` to `μ_i.parabolicRescale` by (2); its times
`(-λ² T_i, 0) ⊆ parabolicTimes (-T_i, 0) λ 0` (`limitTimes_ofReal_sq_mul_subset`). (1):
`Var(μ'_t) = λ² Var(μ_{i, λ⁻² t}) → 0` as `t ↗ 0`.
*Size:* 200–300 lines (natural sub-split: the kernel identity; the conjugate flow with (1), (2);
the support identification (3)). -/
def RowConjugateParabolicRescaleStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ),
    ∃ μ' : (flow S lam i).ConjugateHeatFlow,
      Tendsto (fun t => metricVariance (μ'.probability t))
        (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) ∧
      IntegralMatch S lam i μ' ∧
      Nonempty (PairParabolicIdent (MetricFlowPair.ofConjugateHeatFlowSupport μ') (S.pair i) lam)

/-- **Child (a3) of (R1-a): the row Nash entropy is scale invariant.** If conjugate heat flows
`μ'_i` of the rescaled rows integrate like `μ_{i, λ⁻² ·}` (`IntegralMatch`), then the row Nash
entropy of the rescaled sequence at `λ² τ` is the original one at `τ`, for every `τ ∈ ℝ`.

In TeX: $\mathcal N_{(\mu'_{i,t})}(\lambda^2\tau) = \mathcal N_{(\mu_{i,t})}(\tau)$.

*Why true:* the domain conditions agree (`λ² τ > 0 ↔ τ > 0`, `-λ² τ ∈ (-λ² T_i, 0) ↔
-τ ∈ (-T_i, 0)`, likewise at `λ² τ / 2`), so both sides are junk `0` together. Otherwise
`K'(y, -λ²τ/2; z, -λ²τ) = λ^{-n} K_i(y, -τ/2; z, -τ)`, so by `IntegralMatch` at `-λ²τ/2` the
reproduction integral is `v'(z) = λ^{-n} v(z)`. Where `v(z) ≠ 0`,
`-log(λ^{-n} v) - (n/2) log(4π λ² τ) = -log v - (n/2) log(4π τ)`; and `v ≠ 0` holds
`μ_{i,-τ}`-a.e. since `μ_{i,-τ} = v dg_{i,-τ}` (reproduction through the kernel measures).
`IntegralMatch` at `-λ² τ` then turns the outer integral into the original one.
*Size:* 80–120 lines. -/
def RowNashParabolicRescaleStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam]
    (μ' : ∀ i, (flow S lam i).ConjugateHeatFlow)
    (hvar : ∀ i, Tendsto (fun t => metricVariance ((μ' i).probability t))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0)),
    (∀ i, IntegralMatch S lam i (μ' i)) →
    ∀ i (τ : ℝ), (seq S lam μ' hvar).rowNash i ((lam : ℝ) ^ 2 * τ) = S.rowNash i τ

/-- **(R1-a) over its children (a2), (a3)**: the rows are `seq S λ μ'` for the conjugate heat
flows `μ'_i` of (a2); lifespans by definition, Nash by (a3), identifications by (a2). -/
theorem smoothSeqParabolicRescale_of_children {n : ℕ} [NeZero n]
    (hconj : RowConjugateParabolicRescaleStatement n)
    (hnash : RowNashParabolicRescaleStatement n) :
    SmoothSeqParabolicRescaleStatement n := by
  intro S lam _
  choose μ' hvar hmatch hid using hconj S lam
  exact ⟨seq S lam μ' hvar, fun _ => rfl, hnash S lam μ' hvar hmatch, fun i => hid i⟩

/-- **(R1) over (a2), (a3)**, (R1-b) and (R1-c) being proved. -/
theorem noncollapsedRFLimitRescaleExists_of_rowChildren {n : ℕ} [NeZero n]
    (hconj : RowConjugateParabolicRescaleStatement n)
    (hnash : RowNashParabolicRescaleStatement n) :
    NoncollapsedRFLimitRescaleExistsStatement n :=
  noncollapsedRFLimitRescaleExists_of_rows (smoothSeqParabolicRescale_of_children hconj hnash)

end RicciFlow.Bamler.Structure
