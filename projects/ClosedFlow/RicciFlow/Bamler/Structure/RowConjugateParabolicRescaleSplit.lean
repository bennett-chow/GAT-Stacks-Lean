/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SmoothSeqParabolicRescaleSplit
import RicciFlow.Bamler.Structure.RowNashParabolicRescaleProof
import RicciFlow.Bamler.Structure.MetricFlowRescaleChartConjugateSplit
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling

/-! # Split of (a2): the rescaled conjugate heat flow of a row (J393)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the setting of Subsection 2.3 (l.640–671);
Bamler II, arXiv:2003.07708v2, Lemma 3.4 (parabolic rescaling of metric flows).

`RowConjugateParabolicRescaleStatement n` (`SmoothSeqParabolicRescaleSplit.lean`, child (a2) of
(R1-a)) asks for a conjugate heat flow `μ'` on the metric flow of `g'_t = λ² g_{i, λ⁻² t}` with
`Var(μ'_t) → 0`, `IntegralMatch`, and a `PairParabolicIdent` of its support pair with `S.pair i`.

This file fixes the candidate `μ'_t := μ_{i, λ⁻² t}`, pushed along the identity of `M_i`
(`RowRescale.sliceEquiv`, a measurable equivalence since every slice carries the Borel structure of
`M_i`), and:

* proves (a2-i), the kernel identity `K' dg'_s = K_i dg_{i, λ⁻² s}` at corresponding times
  (`RowRescale.kernel_apply`, from `conjugateKernelMeasure_rescaled`) and the reproduction of the
  candidate measures (`RowRescale.reproduction`), so `RowRescale.conj` is a conjugate heat flow;
* proves `IntegralMatch` for it (`RowRescale.integralMatch_conj`);
* proves (a2-ii), the variance scaling `Var(μ'_t) = λ² Var(μ_{i, λ⁻² t})` from `d_{λ² g} = λ d_g`
  (`RowRescale.metricVariance_prob`, `edistOf_scale`) and hence `Var(μ'_t) → 0`
  (`RowRescale.tendsto_metricVariance_prob`);
* states the remaining child (a2-iii) `RowRescaleSupportIdentStatement n`: the support pair of the
  candidate flow is parabolically identified with `S.pair i`;
* proves `rowConjugateParabolicRescale_of_supportIdent` ((a2) over (a2-iii)),
  `noncollapsedRFLimitRescaleExists_of_supportIdent` ((R1) over (a2-iii), (a3) being proved by
  J392) and `noncollapsedSpacetimeStarCoverFinite_of_supportIdent` (Minkowski (F) over CSR(n,4)
  and (a2-iii)).

No route through hstar, `NashTransferCoreStatement'`, `NashRowOriginalRadius*`, `Lem_tdrrm`(g),
SC / FX inputs or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

namespace SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- The original time `λ⁻² t ∈ (-T_i, 0)` of a time `t ∈ (-λ² T_i, 0)`. -/
def pre (t : limitTimes (lifespan S lam i)) : limitTimes (S.T i) :=
  ⟨(t : ℝ) / (lam : ℝ) ^ 2, div_mem S lam i t.2⟩

/-- The identity of `M_i`, from the slice of the row at `λ⁻² t` to the slice of the rescaled row
at `t` (both carry the Borel structure of `M_i`). -/
def sliceEquiv (t : limitTimes (lifespan S lam i)) :
    (S.rowFlow i).Slice (pre S lam i t) ≃ᵐ (flow S lam i).Slice t where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := fun _ hA => hA
  measurable_invFun := fun _ hA => hA

/-- The candidate measures `μ'_t = μ_{i, λ⁻² t}`, read on the slices of the rescaled row. -/
def prob (t : limitTimes (lifespan S lam i)) : ProbabilityMeasure ((flow S lam i).Slice t) :=
  ((S.μ i).probability (pre S lam i t)).map (sliceEquiv S lam i t)

/-- The identity of `M_i` multiplies the distance by `λ`: `d_{λ² g} = λ d_g`. -/
theorem dist_sliceEquiv (t : limitTimes (lifespan S lam i))
    (x y : (S.rowFlow i).Slice (pre S lam i t)) :
    dist (sliceEquiv S lam i t x) (sliceEquiv S lam i t y) = (lam : ℝ) * dist x y := by
  have key : ∀ p q : S.M i, (riemannianEDistOf (scaleMetric ((lam : ℝ) ^ 2) sq_scale_pos
      (S.g i (0 + (t : ℝ) / (lam : ℝ) ^ 2))) p q).toReal =
        (lam : ℝ) * (riemannianEDistOf (S.g i ((t : ℝ) / (lam : ℝ) ^ 2)) p q).toReal := by
    intro p q
    rw [edistOf_scale, zero_add, Real.sqrt_sq (NNReal.coe_nonneg lam), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg lam)]
  rw [dist_edist, dist_edist]
  exact key x y

/-- **Variance scaling**: `Var(μ'_t) = λ² Var(μ_{i, λ⁻² t})`. -/
theorem metricVariance_prob (t : limitTimes (lifespan S lam i)) :
    metricVariance (prob S lam i t) =
      (lam : ℝ) ^ 2 * metricVariance ((S.μ i).probability (pre S lam i t)) := by
  simp only [metricVariance, prob, ProbabilityMeasure.toMeasure_map, integral_map_equiv,
    dist_sliceEquiv, mul_pow, integral_const_mul]

/-- `t ↦ λ⁻² t` maps `t ↗ 0` in `(-λ² T_i, 0)` to `t ↗ 0` in `(-T_i, 0)`. -/
theorem tendsto_pre :
    Tendsto (pre S lam i) (comap Subtype.val (𝓝[<] (0 : ℝ)))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) := by
  rw [tendsto_comap_iff]
  have h : Tendsto (fun s : ℝ => s / (lam : ℝ) ^ 2) (𝓝[<] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const ((lam : ℝ) ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using
        div_neg_of_neg_of_pos hs sq_scale_pos
  exact h.comp tendsto_comap

/-- **`Var(μ'_t) → 0` as `t ↗ 0`.** -/
theorem tendsto_metricVariance_prob :
    Tendsto (fun t => metricVariance (prob S lam i t))
      (comap Subtype.val (𝓝[<] (0 : ℝ))) (𝓝 0) := by
  have h := ((S.variance_tendsto i).comp (tendsto_pre S lam i)).const_mul ((lam : ℝ) ^ 2)
  rw [mul_zero] at h
  exact h.congr fun t => (metricVariance_prob S lam i t).symm

/-- **The reproduction of the candidate measures** under the kernels of the rescaled flow, for
the row `i` of `S` at scale `λ`. -/
def Reproduction : Prop :=
  ∀ (s t : limitTimes (lifespan S lam i)) (hst : s ≤ t),
    (prob S lam i s : Measure ((flow S lam i).Slice s)) =
      (flow S lam i).kernel s t hst ∘ₘ (prob S lam i t : Measure ((flow S lam i).Slice t))

/-- `λ⁻² s ≤ λ⁻² t` for `s ≤ t`. -/
theorem pre_le {s t : limitTimes (lifespan S lam i)} (hst : s ≤ t) :
    pre S lam i s ≤ pre S lam i t := by
  change (s : ℝ) / (lam : ℝ) ^ 2 ≤ (t : ℝ) / (lam : ℝ) ^ 2
  exact div_le_div_of_nonneg_right hst sq_scale_pos.le

/-- **The kernel identity (a2-i)**: `K'(x, t; ·, s) dg'_s = K_i(x, λ⁻² t; ·, λ⁻² s) dg_{i, λ⁻² s}`,
i.e. the kernels of the rescaled row are those of the row at the original times. -/
theorem kernel_apply {s t : limitTimes (lifespan S lam i)} (hst : s ≤ t) (p : S.M i)
    (A : Set (S.M i)) :
    (flow S lam i).kernel s t hst p A =
      (S.rowFlow i).kernel (pre S lam i s) (pre S lam i t) (pre_le S lam i hst) p A := by
  have hk : conjugateKernelMeasure (metric S lam i) (kernel S lam i) t p s =
      conjugateKernelMeasure (S.g i) (S.K i) ((t : ℝ) / (lam : ℝ) ^ 2) p
        ((s : ℝ) / (lam : ℝ) ^ 2) := by
    have h := conjugateKernelMeasure_rescaled (S.g i) (S.K i) (sq_scale_pos (c := lam)) 0
      ((t : ℝ) / (lam : ℝ) ^ 2) ((s : ℝ) / (lam : ℝ) ^ 2) p
    simp only [sub_zero] at h
    rw [finrank_euclideanSpace_fin, mul_div_cancel₀ _ sq_scale_pos.ne',
      mul_div_cancel₀ _ sq_scale_pos.ne'] at h
    exact h
  have h1 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected _)
    (isRicciFlowOn_rescaled S lam i) (isKernel_rescaled S lam i) hst p
  have h2 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T i)) (S.isRicciFlowOn i)
    (S.isKernel i) (pre_le S lam i hst) p
  exact congrArg (fun m => m A) ((h1.trans hk).trans h2.symm)

/-- **Child (a2-i) holds**: the candidate measures reproduce, by the kernel identity and the
reproduction of `μ_i` at the original times. -/
theorem reproduction : Reproduction S lam i := by
  intro s t hst
  ext A hA
  simp only [prob, ProbabilityMeasure.toMeasure_map]
  rw [MeasurableEquiv.map_apply,
    (S.μ i).reproduction (pre S lam i s) (pre S lam i t) (pre_le S lam i hst),
    Measure.bind_apply ((sliceEquiv S lam i s).measurable hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_map_equiv]
  exact lintegral_congr fun p => (kernel_apply S lam i hst p A).symm

/-- **The candidate conjugate heat flow** `μ'_t = μ_{i, λ⁻² t}` of the rescaled row. -/
def conj : (flow S lam i).ConjugateHeatFlow :=
  ⟨prob S lam i, reproduction S lam i⟩

/-- **`IntegralMatch` holds for the candidate flow.** -/
theorem integralMatch_conj : IntegralMatch S lam i (conj S lam i) :=
  fun t f => by
    change ∫ x : (flow S lam i).Slice t, f x ∂((prob S lam i t :
      Measure ((flow S lam i).Slice t))) = _
    exact integral_map_equiv (sliceEquiv S lam i t) (fun x : (flow S lam i).Slice t => f x)

end SmoothSeq.RowRescale

open SmoothSeq.ParabolicRescaleRow SmoothSeq.RowRescale

/-- **Child (a2-iii) of (a2): support identification.** The support pair of the candidate
conjugate heat flow `μ'_t = μ_{i, λ⁻² t}` (`RowRescale.conj`) on the rescaled row is parabolically
identified with the support pair `S.pair i` of `μ_i`.

In TeX: $(\operatorname{supp}\mu'_t, \lambda\,d_{g_{i,\lambda^{-2}t}}) =
(\operatorname{supp}\mu_{i,\lambda^{-2}t}, d_{g_{i,\lambda^{-2}t}})^{\lambda,0}$ by the identity.

*Why true:* `(-λ² T_i, 0) ⊆ parabolicTimes (-T_i, 0) λ 0` (`limitTimes_ofReal_sq_mul_subset`).
Both supports are all of `M_i` (positivity of the heat kernel: `SmoothSeq.support_μ_eq_univ`,
`SmoothSeq.pair_sliceSupport_eq_univ`; for `μ'` the support of a pushforward along the
homeomorphism `sliceEquiv`). The identity of points `supp μ'_t → ScaledMetric λ (supp
μ_{i, λ⁻² t})` is an isometry (`dist_sliceEquiv`), carries the kernels by the kernel identity
`RowRescale.kernel_apply` (as in `SmoothSeq.RowChoice.pair_map_kernel`,
`parabolicRescale_kernel_apply`) and `μ'_t` to the rescaled `μ_{i, λ⁻² t}` by definition
(`ofConjugateHeatFlowSupport_map_probability`).
*Size:* 120–200 lines (modelled on `Box27RowRescaleIdent.lean`). -/
def RowRescaleSupportIdentStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ),
    Nonempty (PairParabolicIdent (MetricFlowPair.ofConjugateHeatFlowSupport (conj S lam i))
      (S.pair i) lam)

/-- **(a2) over its child (a2-iii)**: `μ' = RowRescale.conj S λ i`, with the reproduction (a2-i),
the variance (a2-ii) and `IntegralMatch` proved here. -/
theorem rowConjugateParabolicRescale_of_supportIdent {n : ℕ} [NeZero n]
    (hsupp : RowRescaleSupportIdentStatement n) :
    RowConjugateParabolicRescaleStatement n := by
  intro S lam _ i
  exact ⟨conj S lam i, tendsto_metricVariance_prob S lam i, integralMatch_conj S lam i,
    hsupp S lam i⟩

/-- **(R1) over (a2-iii) alone**, (a3) being proved (J392, `rowNashParabolicRescale`). -/
theorem noncollapsedRFLimitRescaleExists_of_supportIdent {n : ℕ} [NeZero n]
    (hsupp : RowRescaleSupportIdentStatement n) :
    NoncollapsedRFLimitRescaleExistsStatement n :=
  noncollapsedRFLimitRescaleExists_of_rowChildren
    (rowConjugateParabolicRescale_of_supportIdent hsupp) (rowNashParabolicRescale n)

/-- **Minkowski (F) over CSR(n,4) and (a2-iii)** (J378's
`noncollapsedSpacetimeStarCoverFinite_of_rescaleExists`). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_supportIdent
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hsupp : ∀ (n : ℕ) [NeZero n], RowRescaleSupportIdentStatement n) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_rescaleExists hcsr fun n _ =>
    noncollapsedRFLimitRescaleExists_of_supportIdent (hsupp n)

end RicciFlow.Bamler.Structure
