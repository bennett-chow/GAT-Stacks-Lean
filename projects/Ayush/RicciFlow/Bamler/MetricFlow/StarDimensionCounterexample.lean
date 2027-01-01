/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StarDimensionGeneral
import RicciFlow.Bamler.MetricFlow.EuclideanFlow
import RicciFlow.MeasureTheory.WassersteinOne.TruncatedMoment
/-! # `dim_H* ≤ dim_M*` fails for general metric flows

Bamler journal Definition 3.31 states that `dim_H* S ≤ dim_M* S` "as usual". For
`H`-concentrated flows this holds for every set
(`IsHConcentrated.starHausdorffDim_le_starMinkowskiDim` in `StarDimensionGeneral`). This file
shows that for general metric flows (journal Definition 3.1, without concentration) it fails,
so the sigma-boundedness hypothesis of `starHausdorffDim_le_starMinkowskiDim` cannot be
dropped.

**The flow.** Over the negative times `I = (-∞, 0)`, every slice is `ℝ`. Backward from a point
`x` at time `t`, Brownian motion runs for the time `t - s` and is killed at rate one; when it
is killed it restarts from the backward heat flow `μ_s = N(0, 2|s|) * ρ` of the heavy-tailed
law `ρ = ∑ₙ 2^{-(n+1)} δ_{2^{n+1}}` placed at time `0`:

`ν_{x,t;s} = e^{-(t-s)} N(x, 2(t - s)) + (1 - e^{-(t-s)}) μ_s`.

* Reproduction holds because the survival weights multiply and `μ` is a backward heat flow
  (`resurrectionKernel_comp`).
* The Gaussian regularization law holds because the Euclidean heat kernels satisfy it and
  mixing with a constant preserves it (the mixture lemma
  `lipschitzWith_gaussianQuantileReal_integral`); see `restrictedGaussianLaw_resurrectionKernel`.

**Separation.** `μ_s` has infinite first moment, and rows from different times carry it with
different weights. Truncated first moments then show that any two rows from different times
have infinite transport distance at every common base time
(`wassersteinOnePrimal_resurrectionFlow_eq_top`). So every defined P-star neighbourhood lies in
the time slice of its center (`resurrectionFlow_parabolicNeighborhood_subset`).

**The failure.** The uncountable line `{(t, 0) : t < 0}` meets each neighbourhood in at most
one point. It is not sigma-bounded, so its star-Hausdorff dimension is `∞`, while its
star-Minkowski dimension is `0` (`resurrectionZeroLine_starMinkowskiDim_lt_starHausdorffDim`).
Consequently the flow is not `H`-concentrated for any `H`.

The heavy-tailed law, the survival weights and the resurrection laws, rows and kernels are used
only to build the flow; they live in the namespace `ResurrectionFlow`.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace Bamler.MetricFlow

/-! The objects used only to build the counterexample live in the namespace `ResurrectionFlow`. -/

namespace ResurrectionFlow

/-! ### Moments of the Euclidean heat measures on the line -/

/-- Heat measures on the line have finite first moments. -/
private theorem lintegral_edist_gaussianHeatMeasure_ne_top (τ : ℝ≥0) (x₀ x : ℝ) :
    ∫⁻ z, edist x₀ z ∂gaussianHeatMeasure τ x ≠ ∞ := by
  have hle (z : ℝ) : edist x₀ z ≤ 1 + edist x₀ z ^ 2 := by
    by_cases h : edist x₀ z ≤ 1
    · exact h.trans le_self_add
    · calc edist x₀ z = edist x₀ z * 1 := (mul_one _).symm
        _ ≤ edist x₀ z * edist x₀ z := mul_le_mul_right (not_le.1 h).le _
        _ = edist x₀ z ^ 2 := (sq _).symm
        _ ≤ 1 + edist x₀ z ^ 2 := le_add_self
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_edist_sq_gaussianHeatMeasure]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩

/-- The first moment of a heat measure on the line about `x₀` is at least the distance from `x₀`
to its center (Jensen). -/
private theorem edist_le_lintegral_edist_gaussianHeatMeasure (τ : ℝ≥0) (x₀ x : ℝ) :
    edist x₀ x ≤ ∫⁻ z, edist x₀ z ∂gaussianHeatMeasure τ x := by
  have hmean : ∫ z, (z - x₀) ∂gaussianHeatMeasure τ x = x - x₀ := by
    rw [integral_gaussianHeatMeasure τ x (by fun_prop)]
    have hfun : (fun v : ℝ => x + Real.sqrt (2 * τ) • v - x₀) =
        fun v => (x - x₀) + Real.sqrt (2 * τ) * v := by
      funext v
      rw [smul_eq_mul]
      ring
    rw [hfun, integral_add (integrable_const _)
      ((IsGaussian.integrable_fun_id (μ := stdGaussian ℝ)).const_mul _), integral_const,
      integral_const_mul]
    have h0 : ∫ v, v ∂stdGaussian ℝ = 0 := integral_id_stdGaussian
    rw [h0]
    simp
  calc edist x₀ x = ‖x - x₀‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]
    _ = ‖∫ z, (z - x₀) ∂gaussianHeatMeasure τ x‖ₑ := by rw [hmean]
    _ ≤ ∫⁻ z, ‖z - x₀‖ₑ ∂gaussianHeatMeasure τ x := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z, edist x₀ z ∂gaussianHeatMeasure τ x := by
      simp_rw [edist_comm x₀, edist_eq_enorm_sub]

/-! ### The heavy-tailed law and its backward heat flow -/

/-- The heavy-tailed law `ρ = ∑ₙ 2^{-(n+1)} δ_{2^{n+1}}` on `ℝ`. -/
def heavyLaw : Measure ℝ :=
  Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ) ^ (n + 1))

/-- The heavy-tailed law is a probability measure. -/
instance : IsProbabilityMeasure heavyLaw := by
  constructor
  rw [heavyLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The heavy-tailed law has infinite first moment about `0`. -/
private theorem lintegral_edist_zero_heavyLaw : ∫⁻ z, edist 0 z ∂heavyLaw = ∞ := by
  rw [heavyLaw, lintegral_sum_measure]
  have h (n : ℕ) : ∫⁻ z, edist 0 z ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) •
      Measure.dirac ((2 : ℝ) ^ (n + 1))) = 1 := by
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, edist_dist, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow]
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The heavy-tailed law has infinite first moment about every point. -/
theorem lintegral_edist_heavyLaw (x₀ : ℝ) : ∫⁻ z, edist x₀ z ∂heavyLaw = ∞ := by
  have h : ∫⁻ z, edist 0 z ∂heavyLaw ≤ edist 0 x₀ + ∫⁻ z, edist x₀ z ∂heavyLaw :=
    calc ∫⁻ z, edist 0 z ∂heavyLaw ≤ ∫⁻ z, (edist 0 x₀ + edist x₀ z) ∂heavyLaw :=
          lintegral_mono fun z => edist_triangle _ _ _
      _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_edist_zero_heavyLaw, top_le_iff] at h
  by_contra hne
  exact ENNReal.add_ne_top.2 ⟨edist_ne_top _ _, hne⟩ h

/-- The resurrection law at time `s`: the heavy-tailed law at time `0`, evolved backward by the
heat kernel to time `s`, i.e. `N(0, 2|s|) * ρ`. -/
def resurrectionLaw (s : ℝ) : Measure ℝ :=
  gaussianHeatKernel (Real.toNNReal (-s)) ∘ₘ heavyLaw

/-- The resurrection laws are probability measures. -/
instance (s : ℝ) : IsProbabilityMeasure (resurrectionLaw s) := by
  unfold resurrectionLaw
  infer_instance

/-- The resurrection laws form a backward heat flow. -/
theorem gaussianHeatKernel_comp_resurrectionLaw {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ 0) :
    gaussianHeatKernel (Real.toNNReal (s - r)) ∘ₘ resurrectionLaw s = resurrectionLaw r := by
  rw [resurrectionLaw, resurrectionLaw, Measure.comp_assoc, gaussianHeatKernel_comp,
    ← Real.toNNReal_add (sub_nonneg.2 hrs) (neg_nonneg.2 hs), show s - r + -s = -r by ring]

/-- Each resurrection law has infinite first moment about every point. -/
theorem lintegral_edist_resurrectionLaw (s x₀ : ℝ) :
    ∫⁻ z, edist x₀ z ∂resurrectionLaw s = ∞ := by
  rw [resurrectionLaw, Measure.lintegral_bind (Kernel.measurable _).aemeasurable
    (by fun_prop : Measurable fun z : ℝ => edist x₀ z).aemeasurable]
  refine top_le_iff.1 ?_
  rw [← lintegral_edist_heavyLaw x₀]
  exact lintegral_mono fun w => edist_le_lintegral_edist_gaussianHeatMeasure _ x₀ w

/-! ### The resurrection kernels -/

/-- The survival weight `e^{-(t - s)}` of the killed Brownian motion. -/
def survivalWeight (s t : ℝ) : ℝ := Real.exp (-(t - s))

/-- Survival weights are positive. -/
theorem survivalWeight_pos (s t : ℝ) : 0 < survivalWeight s t := Real.exp_pos _

/-- Survival weights forward in time are at most one. -/
theorem survivalWeight_le_one {s t : ℝ} (hst : s ≤ t) : survivalWeight s t ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 hst))

/-- Survival over no time is certain. -/
private theorem survivalWeight_self (t : ℝ) : survivalWeight t t = 1 := by
  simp [survivalWeight]

/-- Survival weights multiply along consecutive time intervals. -/
theorem survivalWeight_mul (r s t : ℝ) :
    survivalWeight r s * survivalWeight s t = survivalWeight r t := by
  rw [survivalWeight, survivalWeight, survivalWeight, ← Real.exp_add]
  congr 1
  ring

/-- Survival weights decrease strictly in the later time. -/
private theorem survivalWeight_lt_survivalWeight {s t t' : ℝ} (htt' : t < t') :
    survivalWeight s t' < survivalWeight s t :=
  Real.exp_lt_exp.2 (by linarith)

/-- The row `e^{-(t-s)} N(x, 2(t - s)) + (1 - e^{-(t-s)}) μ_s` of the resurrection kernel. -/
def resurrectionRow (s t x : ℝ) : Measure ℝ :=
  ENNReal.ofReal (survivalWeight s t) • gaussianHeatMeasure (Real.toNNReal (t - s)) x +
    ENNReal.ofReal (1 - survivalWeight s t) • resurrectionLaw s

/-- The rows of the resurrection kernel depend measurably on the starting point. -/
private theorem measurable_resurrectionRow (s t : ℝ) : Measurable (resurrectionRow s t) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [resurrectionRow, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact (((Measure.measurable_coe hA).comp (measurable_gaussianHeatMeasure _)).const_mul
    _).add_const _

/-- The rows of the resurrection kernel are probability measures. -/
private theorem isProbabilityMeasure_resurrectionRow {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    IsProbabilityMeasure (resurrectionRow s t x) := by
  constructor
  simp only [resurrectionRow, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (survivalWeight_pos s t).le
    (sub_nonneg.2 (survivalWeight_le_one hst)), add_sub_cancel, ENNReal.ofReal_one]

/-- The resurrection kernels over the negative times. -/
def resurrectionKernel (s t : Iio (0 : ℝ)) (_ : s ≤ t) : Kernel ℝ ℝ :=
  ⟨resurrectionRow s t, measurable_resurrectionRow s t⟩

/-- The rows of the resurrection kernel. -/
theorem resurrectionKernel_apply (s t : Iio (0 : ℝ)) (hst : s ≤ t) (x : ℝ) :
    resurrectionKernel s t hst x = resurrectionRow s t x := rfl

/-- The resurrection kernels are Markov kernels. -/
instance (s t : Iio (0 : ℝ)) (hst : s ≤ t) : IsMarkovKernel (resurrectionKernel s t hst) :=
  ⟨fun x => isProbabilityMeasure_resurrectionRow (Subtype.coe_le_coe.2 hst) x⟩

/-- Equal-time resurrection kernels are the identity. -/
theorem resurrectionKernel_refl (t : Iio (0 : ℝ)) :
    resurrectionKernel t t le_rfl = Kernel.id := by
  ext1 x
  rw [resurrectionKernel_apply, resurrectionRow, survivalWeight_self, sub_self, sub_self,
    Real.toNNReal_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_smul, zero_smul, add_zero,
    ← gaussianHeatKernel_apply, gaussianHeatKernel_zero]

/-- **Reproduction** for the resurrection kernels: the survival weights multiply, the Brownian
parts compose by Chapman–Kolmogorov, and the resurrection laws form a backward heat flow. -/
theorem resurrectionKernel_comp (r s t : Iio (0 : ℝ)) (hrs : r ≤ s) (hst : s ≤ t) :
    resurrectionKernel r s hrs ∘ₖ resurrectionKernel s t hst =
      resurrectionKernel r t (hrs.trans hst) := by
  have hrs' : (r : ℝ) ≤ s := hrs
  have hst' : (s : ℝ) ≤ t := hst
  ext x A hA
  have hmeas : Measurable fun y => gaussianHeatMeasure (Real.toNNReal (s - r)) y A :=
    (Measure.measurable_coe hA).comp (measurable_gaussianHeatMeasure _)
  have hK : ∫⁻ y, gaussianHeatMeasure (Real.toNNReal (s - r)) y A
      ∂gaussianHeatMeasure (Real.toNNReal (t - s)) x =
        gaussianHeatMeasure (Real.toNNReal (t - r)) x A := by
    have h := congrArg (fun κ : Kernel ℝ ℝ => κ x A)
      (gaussianHeatKernel_comp (E := ℝ) (Real.toNNReal (s - r)) (Real.toNNReal (t - s)))
    rw [Kernel.comp_apply' _ _ _ hA, ← Real.toNNReal_add (sub_nonneg.2 hrs')
      (sub_nonneg.2 hst'), show (s : ℝ) - r + (t - s) = t - r by ring] at h
    exact h
  have hM : ∫⁻ y, gaussianHeatMeasure (Real.toNNReal (s - r)) y A ∂resurrectionLaw s =
      resurrectionLaw r A := by
    rw [← gaussianHeatKernel_comp_resurrectionLaw hrs' (le_of_lt s.2),
      Measure.bind_apply hA (Kernel.aemeasurable _)]
    rfl
  set a₁ := survivalWeight r s with ha₁
  set a₂ := survivalWeight s t with ha₂
  have ha₁0 : 0 ≤ a₁ := (survivalWeight_pos _ _).le
  have ha₂0 : 0 ≤ a₂ := (survivalWeight_pos _ _).le
  have ha₁1 : a₁ ≤ 1 := survivalWeight_le_one hrs'
  have ha₂1 : a₂ ≤ 1 := survivalWeight_le_one hst'
  have w1 : ENNReal.ofReal (survivalWeight r t) = ENNReal.ofReal a₂ * ENNReal.ofReal a₁ := by
    rw [← ENNReal.ofReal_mul ha₂0, mul_comm, survivalWeight_mul]
  have w2 : ENNReal.ofReal (1 - survivalWeight r t) =
      ENNReal.ofReal a₂ * ENNReal.ofReal (1 - a₁) + ENNReal.ofReal (1 - a₂) := by
    rw [← ENNReal.ofReal_mul ha₂0, ← ENNReal.ofReal_add (mul_nonneg ha₂0 (sub_nonneg.2 ha₁1))
      (sub_nonneg.2 ha₂1), ← survivalWeight_mul r s t]
    congr 1
    ring
  have w3 : ENNReal.ofReal a₁ + ENNReal.ofReal (1 - a₁) = 1 := by
    rw [← ENNReal.ofReal_add ha₁0 (sub_nonneg.2 ha₁1), add_sub_cancel, ENNReal.ofReal_one]
  rw [Kernel.comp_apply' _ _ _ hA]
  change ∫⁻ y, resurrectionRow r s y A ∂resurrectionRow s t x = resurrectionRow r t x A
  simp only [resurrectionRow, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    lintegral_const_mul _ hmeas, lintegral_const_mul _ hmeas, lintegral_const, lintegral_const,
    measure_univ, measure_univ, mul_one, hK, hM, ← ha₁, ← ha₂, w1, w2,
    ← add_mul (ENNReal.ofReal a₁), w3, one_mul]
  ring

/-- **The Gaussian regularization law** for the resurrection kernels, in the restricted form of
journal Lemma 3.3. The row integral is the `e^{-(t-s)}`-mixture of the Euclidean heat evolution,
which satisfies the law, and of a constant; the mixture lemma preserves the Lipschitz bound. -/
theorem restrictedGaussianLaw_resurrectionKernel :
    RestrictedGaussianLaw (Slice := fun _ : Iio (0 : ℝ) => ℝ) resurrectionKernel := by
  intro s t hst T hT f hf
  have hfm : Measurable f := hf.continuous.measurable
  set τ := Real.toNNReal ((t : ℝ) - s) with hτ
  set a := survivalWeight s t with ha
  have ha0 : 0 ≤ a := (survivalWeight_pos _ _).le
  have ha1 : a ≤ 1 := survivalWeight_le_one (Subtype.coe_le_coe.2 hst.le)
  let β : Measure Bool :=
    ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal (1 - a) • Measure.dirac false
  have hβ : IsProbabilityMeasure β := by
    constructor
    simp only [β, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha0 (sub_nonneg.2 ha1), add_sub_cancel, ENNReal.ofReal_one]
  let F : ℝ → Bool → ℝ := fun x b =>
    cond b (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂gaussianHeatMeasure τ x))
      (gaussianQuantileReal (∫ y, gaussianProfile (f y) ∂resurrectionLaw s))
  have hFL (b : Bool) : LipschitzWith (NNReal.sqrt (τ + T))⁻¹ fun x => F x b := by
    cases b
    · exact (LipschitzWith.const (α := ℝ) _).weaken bot_le
    · exact lipschitzWith_gaussianQuantileReal_heat hT hf τ
  have hFm (x : ℝ) : Measurable (F x) := measurable_of_finite _
  have key (x : ℝ) : ∫ y, gaussianProfile (f y) ∂resurrectionKernel s t hst.le x =
      ∫ b, gaussianProfile (F x b) ∂β := by
    have hK := integrable_gaussianProfile_comp (gaussianHeatMeasure τ x) hfm
    have hM := integrable_gaussianProfile_comp (resurrectionLaw s) hfm
    have hT' := integrable_gaussianProfile_comp (Measure.dirac true) (hFm x)
    have hF' := integrable_gaussianProfile_comp (Measure.dirac false) (hFm x)
    rw [resurrectionKernel_apply, resurrectionRow, ← hτ, ← ha,
      integral_add_measure (hK.smul_measure ENNReal.ofReal_ne_top)
        (hM.smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure (hT'.smul_measure ENNReal.ofReal_ne_top)
        (hF'.smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, F, Bool.cond_true, Bool.cond_false]
    rw [gaussianProfile_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo _ hfm),
      gaussianProfile_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo _ hfm)]
  refine ⟨fun x => gaussianQuantileReal (∫ b, gaussianProfile (F x b) ∂β),
    lipschitzWith_gaussianQuantileReal_integral β hFL hFm, fun x => ?_⟩
  rw [key x, gaussianProfile_gaussianQuantileReal (integral_gaussianProfile_mem_Ioo β (hFm x))]

end ResurrectionFlow

/-! ### The resurrection flow -/

open ResurrectionFlow

/-- **The resurrection flow**: over the negative times, every slice is `ℝ`, and backward from
`(x, t)` Brownian motion is killed at rate one and restarted from the backward heat flow of a
heavy-tailed law. It is a metric flow in the sense of journal Definition 3.1. -/
def resurrectionFlow : MetricFlow.{0} (Iio (0 : ℝ)) :=
  MetricFlow.ofRestrictedGaussianLaw (fun _ => ℝ) resurrectionKernel resurrectionKernel_refl
    resurrectionKernel_comp restrictedGaussianLaw_resurrectionKernel

/-- The kernels of the resurrection flow are the resurrection kernels. -/
theorem resurrectionFlow_kernel (s t : Iio (0 : ℝ)) (hst : s ≤ t) :
    resurrectionFlow.kernel s t hst = resurrectionKernel s t hst := rfl

private theorem wassersteinOnePrimal_resurrectionKernel_eq_top_of_lt {s t t' : Iio (0 : ℝ)}
    (hst : s ≤ t) (hst' : s ≤ t') (htt' : t < t') (x x' : ℝ) :
    wassersteinOnePrimal (resurrectionKernel s t hst x).toProbabilityMeasure
      (resurrectionKernel s t' hst' x').toProbabilityMeasure = ∞ := by
  have htt'' : (t : ℝ) < t' := htt'
  refine wassersteinOnePrimal_eq_top_of_weight_lt (x₀ := (0 : ℝ))
    (P := gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) x) (M := resurrectionLaw s)
    (survivalWeight_lt_survivalWeight htt'') (survivalWeight_le_one (Subtype.coe_le_coe.2 hst))
    rfl ?_ (lintegral_edist_gaussianHeatMeasure_ne_top _ 0 x)
    (lintegral_edist_resurrectionLaw s 0)
  exact Measure.le_add_left le_rfl

private theorem wassersteinOnePrimal_resurrectionFlow_eq_top_of_lt {s t t' : Iio (0 : ℝ)}
    (hst : s ≤ t) (hst' : s ≤ t') (htt' : t < t') (x : resurrectionFlow.Slice t)
    (x' : resurrectionFlow.Slice t') :
    wassersteinOnePrimal (resurrectionFlow.kernelProbability s t hst x)
      (resurrectionFlow.kernelProbability s t' hst' x') = ∞ :=
  wassersteinOnePrimal_resurrectionKernel_eq_top_of_lt hst hst' htt' (x : ℝ) (x' : ℝ)

/-- **Separation.** At every common base time, the conjugate heat kernels of two points at
different times have infinite transport distance. -/
theorem wassersteinOnePrimal_resurrectionFlow_eq_top {s t t' : Iio (0 : ℝ)} (hst : s ≤ t)
    (hst' : s ≤ t') (htt' : t ≠ t') (x : resurrectionFlow.Slice t)
    (x' : resurrectionFlow.Slice t') :
    wassersteinOnePrimal (resurrectionFlow.kernelProbability s t hst x)
      (resurrectionFlow.kernelProbability s t' hst' x') = ∞ := by
  rcases htt'.lt_or_gt with h | h
  · exact wassersteinOnePrimal_resurrectionFlow_eq_top_of_lt hst hst' h x x'
  · rw [wassersteinOnePrimal_comm]
    exact wassersteinOnePrimal_resurrectionFlow_eq_top_of_lt hst' hst h x' x

/-- Every defined P-star neighbourhood of the resurrection flow lies in the time slice of its
center. -/
theorem resurrectionFlow_parabolicNeighborhood_subset (x : resurrectionFlow.SpaceTime)
    (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ Iio (0 : ℝ)) :
    resurrectionFlow.parabolicNeighborhood x A Tm Tp hb ⊆ {y | y.time = x.time} := by
  rintro y ⟨hy, -, hW⟩
  by_contra hne
  rw [wassersteinOnePrimal_resurrectionFlow_eq_top _ hy (Ne.symm hne)] at hW
  exact not_top_lt hW

/-- The zero line `{(t, 0) : t < 0}` of the resurrection flow. -/
def resurrectionZeroLine : Set resurrectionFlow.SpaceTime :=
  range fun t : Iio (0 : ℝ) => (⟨t, (0 : ℝ)⟩ : resurrectionFlow.SpaceTime)

/-- The zero line meets every defined neighbourhood in at most one point. -/
theorem resurrectionZeroLine_inter_parabolicNeighborhood_subset (x : resurrectionFlow.SpaceTime)
    (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ Iio (0 : ℝ)) :
    resurrectionZeroLine ∩ resurrectionFlow.parabolicNeighborhood x A Tm Tp hb ⊆
      {(⟨x.time, (0 : ℝ)⟩ : resurrectionFlow.SpaceTime)} := by
  rintro _ ⟨⟨t, rfl⟩, hy⟩
  have ht : t = x.time := resurrectionFlow_parabolicNeighborhood_subset x A Tm Tp hb hy
  subst ht
  rfl

/-- The zero line is uncountable. -/
theorem not_countable_resurrectionZeroLine : ¬resurrectionZeroLine.Countable := by
  intro h
  have hsub : Iio (0 : ℝ) ⊆
      (fun y : resurrectionFlow.SpaceTime => (y.time : ℝ)) '' resurrectionZeroLine :=
    fun r hr => ⟨⟨⟨r, hr⟩, (0 : ℝ)⟩, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
  have h0 := (h.image _).mono hsub |>.measure_zero (volume : Measure ℝ)
  rw [Real.volume_Iio] at h0
  exact ENNReal.top_ne_zero h0

/-- The zero line is not covered by countably many defined neighbourhoods. -/
theorem not_isStarSigmaBounded_resurrectionZeroLine :
    ¬resurrectionFlow.IsStarSigmaBounded resurrectionZeroLine :=
  not_isStarSigmaBounded_of_countable_inter not_countable_resurrectionZeroLine
    fun x A Tm Tp hb => ((countable_singleton _).mono
      (resurrectionZeroLine_inter_parabolicNeighborhood_subset x A Tm Tp hb))

/-- The zero line has star-Minkowski dimension `0`. -/
theorem resurrectionZeroLine_starMinkowskiDim :
    resurrectionFlow.starMinkowskiDim resurrectionZeroLine = 0 :=
  starMinkowskiDim_eq_zero_of_finite_inter
    (fun x A Tm Tp hb => (finite_singleton _).subset
      (resurrectionZeroLine_inter_parabolicNeighborhood_subset x A Tm Tp hb))
    fun y _ => Eventually.of_forall fun _ =>
      (sub_le_self _ (NNReal.coe_nonneg _)).trans_lt y.time.2

/-- The zero line has star-Hausdorff dimension `∞`. -/
theorem resurrectionZeroLine_starHausdorffDim :
    resurrectionFlow.starHausdorffDim resurrectionZeroLine = ∞ :=
  starHausdorffDim_eq_top_of_not_isStarSigmaBounded not_isStarSigmaBounded_resurrectionZeroLine

/-- **`dim_H* ≤ dim_M*` fails without sigma-boundedness.** In the resurrection flow, the zero
line has star-Minkowski dimension `0` and star-Hausdorff dimension `∞`. -/
theorem resurrectionZeroLine_starMinkowskiDim_lt_starHausdorffDim :
    resurrectionFlow.starMinkowskiDim resurrectionZeroLine <
      resurrectionFlow.starHausdorffDim resurrectionZeroLine := by
  rw [resurrectionZeroLine_starMinkowskiDim, resurrectionZeroLine_starHausdorffDim]
  exact ENNReal.zero_lt_top

/-- **Bamler's inequality `dim_H* S ≤ dim_M* S` does not hold for every set of every metric
flow**, even over an interval of times, the standing hypothesis of journal Definitions 3.30 and
3.31: the counterexample is a metric flow over `(-∞, 0)`. -/
theorem exists_starMinkowskiDim_lt_starHausdorffDim :
    ∃ (F : MetricFlow.{0} (Iio (0 : ℝ))) (S : Set F.SpaceTime),
      F.starMinkowskiDim S < F.starHausdorffDim S :=
  ⟨resurrectionFlow, _, resurrectionZeroLine_starMinkowskiDim_lt_starHausdorffDim⟩

/-- The resurrection flow is not `H`-concentrated for any `H`: otherwise every set would satisfy
Bamler's inequality. -/
theorem not_isHConcentrated_resurrectionFlow (H : ℝ≥0) :
    ¬resurrectionFlow.IsHConcentrated H := fun hF =>
  (hF.starHausdorffDim_le_starMinkowskiDim resurrectionZeroLine).not_gt
    resurrectionZeroLine_starMinkowskiDim_lt_starHausdorffDim

end Bamler.MetricFlow
