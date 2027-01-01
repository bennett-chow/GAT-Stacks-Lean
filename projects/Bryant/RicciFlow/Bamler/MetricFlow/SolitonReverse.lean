/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonSelfSimilarity
import RicciFlow.Bamler.MetricFlow.TransportMixture
import RicciFlow.MeasureTheory.WassersteinOne.Space
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.Probability.Kernel.MixtureConvergence
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Metric solitons from self-similarities

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.43, reverse direction ("vice versa", pp. 1158–1159); arXiv 2008.09298v2,
`Prop_metric_soliton_properties`.

Let `𝒳` be an `H`-concentrated metric flow over a soliton time set, with self-similarities
`SelfSimilarity` (source (a) and (b)) and one nonempty slice. Then there is a unique conjugate heat
flow `(μ_t)` with finite first moments such that `(ψ_λ)_* μ_t = μ_{λ² t}` for every `λ ∈ (0, 1]`
(source (c)), and `(𝒳, (μ_t))` is a metric soliton (`SelfSimilarity.existsUnique_conjugateHeatFlow`,
`SelfSimilarity.isMetricSoliton_flow`).

## Corrections to the printed proof

These were approved in the reverse-contract review.
- **P1.** The scale from `t` to a base time `t₀ ≥ t` is `√(t₀/t)`, not `t₀/t` (`forward`).
- **P2.** The model metric is `|t₀|^{-1/2} d_{t₀}`, not `d_{t₀}` (`model`).
- **P3.** The model measure at parameter `σ ≥ 0` is `ν_{ψ_{e^{-σ/2}}(y); t₀}`
  (`model_measure_apply`).
- **Nonemptiness.** One nonempty slice is assumed. The all-empty flow satisfies the other
  hypotheses but carries no conjugate heat flow (`SolitonEmptyExample`).

## Proof

For a base time `t`, the half-step operator `halfStep t` is mixing with the Markov kernel
`x ↦ ν_{ψ_{1/2}(x); t}` on `𝒳_t`.
- **Contraction.** It is a `½`-contraction in primal Wasserstein distance.
- **Finite start.** It moves every point mass a finite distance.
- **Fixed point.** It therefore has a fixed point `fixedPoint` at finite distance from the point
  masses.
- **Iterates.** Its iterates are the explicit kernels `x ↦ ν_{ψ_{2^{-n}}(x); t}`
  (`coe_halfStep_iterate`). They converge weakly to the fixed point from every point mass.
- **Uniqueness.** By dominated convergence against bounded continuous tests, every invariant
  probability measure equals that fixed point, with no moment assumption
  (`eq_fixedPoint_of_halfStep_eq`).

The flow is the fixed point at every time. Its reproduction law and its invariance under every scale
both follow from this uniqueness: kernel mixtures and the time-to-time maps intertwine the half-step
operators (`halfStep_kernel_comp`, `halfStep_map_forward`).

The printed dyadic gluing is therefore not needed. Its compatibility statement is the special case
`map_forward_flow`.

The sharp variance bound for an arbitrary metric soliton is in `SolitonVariance.lean`.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Topology

universe u

noncomputable section

namespace Bamler

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)

theorem half_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num

theorem half_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num

/-- The time `t/4 = (1/2)² t`, the target of `ψ_{1/2}`. -/
abbrev quarterTime (t : I) : I := hI.scaledTime (1 / 2) half_pos half_le_one t

/-- The dyadic time `4^{-n} t = (2^{-n})² t`. -/
abbrev dyadicTime (n : ℕ) (t : I) : I :=
  hI.scaledTime ((1 / 2) ^ n) (pow_pos half_pos n) (pow_le_one₀ (by norm_num) half_le_one) t

/-- The model time `e^{-σ} t₀ ∈ I` of a parameter `σ ≥ 0`: the later time realizing the parameter
`σ = log(t₀ / (e^{-σ} t₀))` (correction P3). -/
def modelTime (t₀ : I) (σ : ℝ) (hσ : 0 ≤ σ) : I :=
  ⟨exp (-σ) * t₀, hI.Ico_subset t₀.2 ⟨by
    have := hI.neg t₀.2
    have he : exp (-σ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    nlinarith, by
    have := hI.neg t₀.2
    nlinarith [exp_pos (-σ)]⟩⟩

theorem le_modelTime (t₀ : I) (σ : ℝ) (hσ : 0 ≤ σ) : t₀ ≤ hI.modelTime t₀ σ hσ := by
  change (t₀ : ℝ) ≤ exp (-σ) * t₀
  have := hI.neg t₀.2
  have he : exp (-σ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  nlinarith

include hI in
/-- The normalization factor `|t₀|^{-1/2}` is nonzero. -/
theorem neZero_solitonScale_inv (t₀ : I) : NeZero (MetricFlow.solitonScale t₀)⁻¹ :=
  ⟨inv_ne_zero (MetricFlow.solitonScale_pos (hI.neg t₀.2)).ne'⟩

end IsSolitonTimes

namespace MetricFlow

variable {I : Set ℝ}

/-- The normalized base slice `(𝒳_{t₀}, |t₀|^{-1/2} d_{t₀})` of a metric flow over a soliton time
set: the model space of the reverse construction (correction P2 of the printed proof). The soliton
time set is a parameter so that its metric instance can use `t₀ < 0`. -/
def NormalizedSlice (_hI : IsSolitonTimes I) (F : MetricFlow.{u} I) (t₀ : I) : Type u :=
  ScaledMetric (solitonScale t₀)⁻¹ (F.Slice t₀)

namespace NormalizedSlice

variable (hI : IsSolitonTimes I) (F : MetricFlow.{u} I) (t₀ : I)

instance : MetricSpace (NormalizedSlice hI F t₀) :=
  haveI := hI.neZero_solitonScale_inv t₀
  inferInstanceAs (MetricSpace (ScaledMetric (solitonScale t₀)⁻¹ (F.Slice t₀)))

instance : MeasurableSpace (NormalizedSlice hI F t₀) :=
  inferInstanceAs (MeasurableSpace (ScaledMetric (solitonScale t₀)⁻¹ (F.Slice t₀)))

instance : BorelSpace (NormalizedSlice hI F t₀) := ⟨rfl⟩

/-- The identification of the base slice with its normalization. -/
def equiv : F.Slice t₀ ≃ NormalizedSlice hI F t₀ := ScaledMetric.equiv _ _

/-- A point of the base slice, in the normalized slice. -/
def mk (x : F.Slice t₀) : NormalizedSlice hI F t₀ := ScaledMetric.mk x

/-- The underlying point of the base slice. -/
def val (y : NormalizedSlice hI F t₀) : F.Slice t₀ := ScaledMetric.val y

@[simp] theorem val_mk (x : F.Slice t₀) : val hI F t₀ (mk hI F t₀ x) = x := rfl

@[simp] theorem mk_val (y : NormalizedSlice hI F t₀) : mk hI F t₀ (val hI F t₀ y) = y := rfl

@[simp] theorem equiv_apply (x : F.Slice t₀) : equiv hI F t₀ x = mk hI F t₀ x := rfl

/-- Normalized distances are `|t₀|^{-1/2}` times slice distances. -/
theorem dist_mk (x y : F.Slice t₀) :
    dist (mk hI F t₀ x) (mk hI F t₀ y) = (solitonScale t₀ : ℝ)⁻¹ * dist x y := by
  rw [← NNReal.coe_inv]
  rfl

theorem measurable_mk : Measurable (mk hI F t₀) :=
  haveI := hI.neZero_solitonScale_inv t₀
  ScaledMetric.measurable_mk

end NormalizedSlice


namespace SelfSimilarity

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} (S : SelfSimilarity hI F)

/-! ### Return kernels -/

/-- The return kernel `x ↦ ν_{f(x); t}` on `𝒳_t` through a later time `t'`, where `f` is the
time-to-time map `𝒳_t → 𝒳_{t'}`. -/
def returnKernel (t t' : I) (h : t ≤ t') : Kernel (F.Slice t) (F.Slice t) :=
  (F.kernel t t' h).comap (S.forward t t' h) (S.measurable_forward h)

instance (t t' : I) (h : t ≤ t') : IsMarkovKernel (S.returnKernel t t' h) := by
  unfold returnKernel
  infer_instance

theorem returnKernel_apply (t t' : I) (h : t ≤ t') (x : F.Slice t) :
    S.returnKernel t t' h x = F.kernel t t' h (S.forward t t' h x) := rfl

/-- Mixing with a return kernel is mixing with the backward kernel after the time-to-time map. -/
theorem returnKernel_comp (t t' : I) (h : t ≤ t') (ρ : Measure (F.Slice t)) :
    S.returnKernel t t' h ∘ₘ ρ = F.kernel t t' h ∘ₘ ρ.map (S.forward t t' h) := by
  rw [← Measure.deterministic_comp_eq_map (S.measurable_forward h), Measure.comp_assoc,
    Kernel.comp_deterministic_eq_comap]
  rfl

theorem returnKernel_eq_id {t t' : I} (h : t ≤ t') (he : t' = t) :
    S.returnKernel t t' h = Kernel.id := by
  subst he
  ext1 x
  rw [returnKernel_apply, F.kernel_refl, forward_self]

/-- Return kernels of a common ratio compose: `R_{t→t₁} ∘ R_{t→t'} = R_{t→t''}` when
`t₁/t = t''/t'`. -/
theorem returnKernel_comp_returnKernel {t t₁ t' t'' : I} (h₁ : t ≤ t₁) (h : t ≤ t')
    (h'' : t ≤ t'') (hr : (t₁ : ℝ) * t' = t * t'') :
    S.returnKernel t t₁ h₁ ∘ₖ S.returnKernel t t' h = S.returnKernel t t'' h'' := by
  have ht0 := hI.neg t.2
  have ht'0 := hI.neg t'.2
  have ht' : t' ≤ t'' := by
    change (t' : ℝ) ≤ t''
    have h₁' : (t : ℝ) ≤ t₁ := h₁
    nlinarith
  have h₁'' : t₁ ≤ t'' := by
    change (t₁ : ℝ) ≤ t''
    have h' : (t : ℝ) ≤ t' := h
    have ht₁0 := hI.neg t₁.2
    nlinarith
  ext1 x
  rw [Kernel.comp_apply, returnKernel_comp, returnKernel_apply,
    S.map_forward_kernel h h₁'' h₁ ht' hr, returnKernel_apply, ← Kernel.comp_apply, F.kernel_comp,
    S.forward_forward]

/-! ### The half-step operator -/

/-- The **half-step operator** of the printed reverse proof at a base time `t`:
`ρ ↦ ∫ ν_{ψ_{1/2}(x); t} dρ(x)`, where `ψ_{1/2} : 𝒳_t → 𝒳_{t/4}`. -/
def halfStep (t : I) (ρ : ProbabilityMeasure (F.Slice t)) : ProbabilityMeasure (F.Slice t) :=
  (S.returnKernel t (hI.quarterTime t) (hI.le_scaledTime _ _ _ t) ∘ₘ
    (ρ : Measure (F.Slice t))).toProbabilityMeasure

theorem coe_halfStep (t : I) (ρ : ProbabilityMeasure (F.Slice t)) :
    (S.halfStep t ρ : Measure (F.Slice t)) =
      S.returnKernel t (hI.quarterTime t) (hI.le_scaledTime _ _ _ t) ∘ₘ (ρ : Measure (F.Slice t)) :=
  rfl

/-- The half-step operator through `ψ_{1/2}`. -/
theorem coe_halfStep_eq_psi (t : I) (ρ : ProbabilityMeasure (F.Slice t)) :
    (S.halfStep t ρ : Measure (F.Slice t)) =
      F.kernel t (hI.quarterTime t) (hI.le_scaledTime _ _ _ t) ∘ₘ
        (ρ : Measure (F.Slice t)).map (S.psi (1 / 2) IsSolitonTimes.half_pos
          IsSolitonTimes.half_le_one t) := by
  rw [coe_halfStep, returnKernel_comp, S.psi_eq_forward]

/-- **Iterate-mixture identity**: the `n`-th iterate of the half-step is mixing with the return
kernel through the dyadic time `4^{-n} t`. -/
theorem coe_halfStep_iterate (t : I) (n : ℕ) (ρ : ProbabilityMeasure (F.Slice t)) :
    (((S.halfStep t)^[n] ρ : ProbabilityMeasure (F.Slice t)) : Measure (F.Slice t)) =
      S.returnKernel t (hI.dyadicTime n t) (hI.le_scaledTime _ _ _ t) ∘ₘ
        (ρ : Measure (F.Slice t)) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id, S.returnKernel_eq_id _ (Subtype.ext (by simp)),
      Measure.id_comp]
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_halfStep, ih,
      Measure.comp_assoc, S.returnKernel_comp_returnKernel]
    simp only [IsSolitonTimes.coe_scaledTime, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    ring

/-- The `n`-th iterate from a point mass is the explicit transition probability
`ν_{ψ_{2^{-n}}(x); t}`. -/
theorem coe_halfStep_iterate_dirac (t : I) (n : ℕ) (x : F.Slice t) :
    (((S.halfStep t)^[n] (Measure.dirac x).toProbabilityMeasure : ProbabilityMeasure (F.Slice t)) :
      Measure (F.Slice t)) =
      F.kernel t (hI.dyadicTime n t) (hI.le_scaledTime _ _ _ t)
        (S.forward t _ (hI.le_scaledTime _ _ _ t) x) := by
  rw [coe_halfStep_iterate, Measure.coe_toProbabilityMeasure,
    Measure.dirac_bind (Kernel.measurable _), returnKernel_apply]

/-- `ψ_{1/2}` multiplies distances by `1/2`. -/
theorem lipschitzWith_psi_half (t : I) :
    LipschitzWith (1 / 2) (S.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t) :=
  LipschitzWith.of_dist_le_mul fun x y => (S.dist_psi _ _ _ t x y).le

/-- **Contraction**: the half-step operator is a `½`-contraction in primal Wasserstein distance. -/
theorem wassersteinOnePrimal_halfStep_le (t : I) (ρ ρ' : ProbabilityMeasure (F.Slice t)) :
    wassersteinOnePrimal (S.halfStep t ρ) (S.halfStep t ρ') ≤
      (1 / 2 : ℝ≥0) * wassersteinOnePrimal ρ ρ' := by
  have e (ν : ProbabilityMeasure (F.Slice t)) : S.halfStep t ν =
      (F.kernel t (hI.quarterTime t) (hI.le_scaledTime _ _ _ t) ∘ₘ
        ((ν.map (S.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t) :
          ProbabilityMeasure _) : Measure _)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_halfStep_eq_psi, Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_map]
  rw [e, e]
  exact (wassersteinOnePrimal_comp_le F t _ _ _ _).trans
    (wassersteinOnePrimal_map_le ρ ρ' (S.lipschitzWith_psi_half t))

/-- The half-step operator on the complete extended Wasserstein space. -/
def halfStepW (t : I) (w : WassersteinOne (F.Slice t)) : WassersteinOne (F.Slice t) :=
  WassersteinOne.ofProbabilityMeasure (S.halfStep t w.toProbabilityMeasure)

theorem contractingWith_halfStepW (t : I) : ContractingWith (1 / 2) (S.halfStepW t) :=
  ⟨by norm_num, fun w w' => S.wassersteinOnePrimal_halfStep_le t _ _⟩

theorem halfStepW_iterate (t : I) (n : ℕ) (ρ : ProbabilityMeasure (F.Slice t)) :
    (S.halfStepW t)^[n] (WassersteinOne.ofProbabilityMeasure ρ) =
      WassersteinOne.ofProbabilityMeasure ((S.halfStep t)^[n] ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

/-- **Finite start**: on an `H`-concentrated flow, the half-step moves every point mass a finite
distance. -/
theorem edist_halfStepW_dirac_ne_top {H : ℝ≥0} (hF : F.IsHConcentrated H) (t : I)
    (x : F.Slice t) :
    edist (WassersteinOne.ofProbabilityMeasure (Measure.dirac x).toProbabilityMeasure)
      (S.halfStepW t (WassersteinOne.ofProbabilityMeasure (Measure.dirac x).toProbabilityMeasure)) ≠
      ∞ := by
  rw [WassersteinOne.edist_eq]
  have h : (S.halfStep t)^[1] (Measure.dirac x).toProbabilityMeasure =
      F.kernelProbability t (hI.dyadicTime 1 t) (hI.le_scaledTime _ _ _ t)
        (S.forward t (hI.dyadicTime 1 t) (hI.le_scaledTime _ _ _ t) x) :=
    ProbabilityMeasure.toMeasure_injective (S.coe_halfStep_iterate_dirac t 1 x)
  change wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
    ((S.halfStep t)^[1] (Measure.dirac x).toProbabilityMeasure) ≠ ∞
  rw [h]
  exact wassersteinOnePrimal_dirac_kernelProbability_ne_top F hF _ _ _ _ x

/-! ### The fixed point at a base time -/

variable {H : ℝ≥0} (hF : F.IsHConcentrated H)

/-- The fixed point of the half-step operator at `t`, reached from the point mass `δ_x`. -/
def fixedPoint (t : I) (x : F.Slice t) : ProbabilityMeasure (F.Slice t) :=
  (ContractingWith.efixedPoint (S.halfStepW t) (S.contractingWith_halfStepW t) _
    (S.edist_halfStepW_dirac_ne_top hF t x)).toProbabilityMeasure

theorem halfStep_fixedPoint (t : I) (x : F.Slice t) :
    S.halfStep t (S.fixedPoint hF t x) = S.fixedPoint hF t x :=
  congrArg WassersteinOne.toProbabilityMeasure
    ((S.contractingWith_halfStepW t).efixedPoint_isFixedPt (S.edist_halfStepW_dirac_ne_top hF t x))

/-- The fixed point is at finite primal distance from every point mass. -/
theorem wassersteinOnePrimal_dirac_fixedPoint_ne_top (t : I) (x y : F.Slice t) :
    wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure (S.fixedPoint hF t x) ≠ ∞ := by
  have hx := (S.contractingWith_halfStepW t).edist_efixedPoint_lt_top
    (S.edist_halfStepW_dirac_ne_top hF t x)
  rw [WassersteinOne.edist_eq] at hx
  refine ne_top_of_le_ne_top ?_ (wassersteinOnePrimal_triangle _
    (Measure.dirac x).toProbabilityMeasure _)
  refine ENNReal.add_ne_top.mpr ⟨?_, hx.ne⟩
  rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_dirac_dirac]
  exact edist_ne_top _ _

/-- The fixed point does not depend on the starting point mass. -/
theorem fixedPoint_eq (t : I) (x y : F.Slice t) : S.fixedPoint hF t x = S.fixedPoint hF t y := by
  unfold fixedPoint
  rw [(S.contractingWith_halfStepW t).efixedPoint_eq_of_edist_lt_top
    (S.edist_halfStepW_dirac_ne_top hF t x) (S.edist_halfStepW_dirac_ne_top hF t y)]
  rw [WassersteinOne.edist_eq, wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_dirac_dirac]
  exact edist_ne_top _ _

/-- The iterates from every point mass converge weakly to the fixed point. -/
theorem tendsto_halfStep_iterate_dirac (t : I) (x : F.Slice t) :
    Tendsto (fun n => (S.halfStep t)^[n] (Measure.dirac x).toProbabilityMeasure) atTop
      (𝓝 (S.fixedPoint hF t x)) := by
  have h := (WassersteinOne.continuous_toProbabilityMeasure.tendsto _).comp
    ((S.contractingWith_halfStepW t).tendsto_iterate_efixedPoint
      (S.edist_halfStepW_dirac_ne_top hF t x))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, halfStepW_iterate]

/-- **Uniqueness among all probability measures**: every probability measure invariant under the
half-step operator is its fixed point. No moment assumption is made. -/
theorem eq_fixedPoint_of_halfStep_eq (t : I) (x : F.Slice t) {ρ : ProbabilityMeasure (F.Slice t)}
    (hρ : S.halfStep t ρ = ρ) : ρ = S.fixedPoint hF t x := by
  have hrow (y : F.Slice t) : Tendsto (fun n =>
      (S.returnKernel t (hI.dyadicTime n t) (hI.le_scaledTime _ _ _ t) y).toProbabilityMeasure)
      atTop (𝓝 (S.fixedPoint hF t x)) := by
    rw [S.fixedPoint_eq hF t x y]
    refine (S.tendsto_halfStep_iterate_dirac hF t y).congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_halfStep_iterate_dirac, Measure.coe_toProbabilityMeasure, returnKernel_apply]
  apply ProbabilityMeasure.toMeasure_injective
  refine Kernel.eq_of_comp_eq hrow (Eventually.of_forall fun n => ?_)
  rw [← coe_halfStep_iterate, Function.iterate_fixed hρ]

/-- The fixed point satisfies `Var ≤ H |t|`: the explicit iterates from a point mass satisfy it,
and variance is weakly lower semicontinuous. -/
theorem metricVariance_fixedPoint_le (t : I) (x : F.Slice t) :
    metricVariance (S.fixedPoint hF t x : Measure (F.Slice t)) (S.fixedPoint hF t x) ≤
      ENNReal.ofReal (H * |(t : ℝ)|) := by
  have hlim := S.tendsto_halfStep_iterate_dirac hF t x
  refine metricVariance_le_of_tendsto hlim hlim (Eventually.of_forall fun n => ?_)
  rw [coe_halfStep_iterate_dirac]
  refine (hF _ _ _ _ _).trans ?_
  have hd := hI.neg (hI.dyadicTime n t).2
  rw [edist_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ H.2)
  rw [abs_of_neg (hI.neg t.2)]
  linarith

/-! ### Intertwining -/

/-- Backward kernel mixtures intertwine the half-step operators. -/
theorem halfStep_kernel_comp {s t : I} (hst : s ≤ t) (ρ : ProbabilityMeasure (F.Slice t)) :
    S.halfStep s (F.kernel s t hst ∘ₘ (ρ : Measure (F.Slice t))).toProbabilityMeasure =
      (F.kernel s t hst ∘ₘ (S.halfStep t ρ : Measure (F.Slice t))).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  have hs₁ : hI.quarterTime s ≤ hI.quarterTime t := hI.scaledTime_mono _ _ _ hst
  rw [coe_halfStep, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    coe_halfStep, returnKernel_comp, returnKernel_comp,
    S.map_forward_comp hst hs₁ (hI.le_scaledTime _ _ _ s) (hI.le_scaledTime _ _ _ t)
      (by simp only [IsSolitonTimes.coe_scaledTime]; ring),
    Measure.comp_assoc, Measure.comp_assoc, F.kernel_comp, F.kernel_comp]

/-- The time-to-time maps intertwine the half-step operators. -/
theorem halfStep_map_forward {t t' : I} (h : t ≤ t') (ρ : ProbabilityMeasure (F.Slice t)) :
    S.halfStep t' (ρ.map (S.forward t t' h)) = (S.halfStep t ρ).map (S.forward t t' h) := by
  apply ProbabilityMeasure.toMeasure_injective
  have h₁ : hI.quarterTime t ≤ hI.quarterTime t' := hI.scaledTime_mono _ _ _ h
  rw [coe_halfStep, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    coe_halfStep, returnKernel_comp, returnKernel_comp,
    S.map_forward_comp (hI.le_scaledTime _ _ _ t) (hI.le_scaledTime _ _ _ t') h h₁
      (by simp only [IsSolitonTimes.coe_scaledTime]; ring),
    Measure.map_map (S.measurable_forward _) (S.measurable_forward _),
    Measure.map_map (S.measurable_forward _) (S.measurable_forward _)]
  congr 2
  funext x
  simp only [Function.comp_apply, S.forward_forward]

/-- The time-to-time maps carry fixed points to fixed points. -/
theorem map_forward_fixedPoint {t t' : I} (h : t ≤ t') (x : F.Slice t) (x' : F.Slice t') :
    (S.fixedPoint hF t x).map (S.forward t t' h) = S.fixedPoint hF t' x' :=
  S.eq_fixedPoint_of_halfStep_eq hF t' x' (by rw [S.halfStep_map_forward, halfStep_fixedPoint])

/-! ### The self-similar conjugate heat flow -/

/-- **The self-similar conjugate heat flow** of an `H`-concentrated flow with self-similarities and
one nonempty slice: at every time, the fixed point of the half-step operator. -/
def flow {t₀ : I} (hne : Nonempty (F.Slice t₀)) : F.ConjugateHeatFlow where
  probability t := S.fixedPoint hF t (Classical.choice (S.nonempty_slice hne t))
  reproduction s t hst := by
    have h := S.eq_fixedPoint_of_halfStep_eq hF s (Classical.choice (S.nonempty_slice hne s))
      (ρ := (F.kernel s t hst ∘ₘ
        (S.fixedPoint hF t (Classical.choice (S.nonempty_slice hne t)) :
          Measure (F.Slice t))).toProbabilityMeasure)
      (by rw [S.halfStep_kernel_comp, halfStep_fixedPoint])
    exact (congrArg ProbabilityMeasure.toMeasure h).symm

variable {t₀ : I} (hne : Nonempty (F.Slice t₀))

theorem flow_probability (t : I) (x : F.Slice t) :
    (S.flow hF hne).probability t = S.fixedPoint hF t x :=
  S.fixedPoint_eq hF t _ x

theorem halfStep_flow (t : I) :
    S.halfStep t ((S.flow hF hne).probability t) = (S.flow hF hne).probability t :=
  S.halfStep_fixedPoint hF t _

/-- **Finite first moments**: every probability of the flow is at finite primal transport distance
from every point mass. -/
theorem wassersteinOnePrimal_dirac_flow_ne_top (t : I) (y : F.Slice t) :
    wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure ((S.flow hF hne).probability t) ≠
      ∞ :=
  S.wassersteinOnePrimal_dirac_fixedPoint_ne_top hF t _ y

/-- **Invariance** under the time-to-time maps. The dyadic compatibility of the printed proof is
the case `t' = 4^{-n} t`. -/
theorem map_forward_flow {t t' : I} (h : t ≤ t') :
    ((S.flow hF hne).probability t : Measure (F.Slice t)).map (S.forward t t' h) =
      (S.flow hF hne).probability t' := by
  rw [← ProbabilityMeasure.toMeasure_map]
  exact congrArg ProbabilityMeasure.toMeasure (S.map_forward_fixedPoint hF h _ _)

/-- **Source (c) at every scale**: `(ψ_λ)_* μ_t = μ_{λ² t}` for every `λ ∈ (0, 1]`. -/
theorem map_psi_flow (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    ((S.flow hF hne).probability t : Measure (F.Slice t)).map (S.psi c hc0 hc1 t) =
      (S.flow hF hne).probability (hI.scaledTime c hc0 hc1 t) := by
  rw [S.psi_eq_forward, S.map_forward_flow]

/-- Invariance under the transfers between arbitrary times. -/
theorem map_transfer_flow (t t' : I) :
    ((S.flow hF hne).probability t : Measure (F.Slice t)).map (S.transfer t t') =
      (S.flow hF hne).probability t' := by
  rw [← S.map_forward_flow hF hne (min_le_left t t'), Measure.map_map (S.measurable_transfer t t')
    (S.measurable_forward _), ← S.map_forward_flow hF hne (min_le_right t t')]
  congr 1
  funext x
  exact S.transfer_forward _ _ x

/-- The flow satisfies `Var(μ_t) ≤ H |t|`. -/
theorem metricVariance_flow_le (t : I) :
    metricVariance ((S.flow hF hne).probability t : Measure (F.Slice t))
      ((S.flow hF hne).probability t) ≤ ENNReal.ofReal (H * |(t : ℝ)|) :=
  S.metricVariance_fixedPoint_le hF t _

/-- **Uniqueness**: a conjugate heat flow invariant under `ψ_{1/2}` at every time is the
self-similar flow. No moment assumption is made. -/
theorem eq_flow_of_map_psi_half (ν : F.ConjugateHeatFlow)
    (hν : ∀ t, (ν.probability t : Measure (F.Slice t)).map
      (S.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t) =
        ν.probability (hI.quarterTime t)) :
    ν = S.flow hF hne := by
  apply ConjugateHeatFlow.ext F
  intro t
  rw [S.flow_probability hF hne t (Classical.choice (S.nonempty_slice hne t))]
  apply S.eq_fixedPoint_of_halfStep_eq hF t
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_halfStep_eq_psi, hν, ← ν.reproduction]

/-- **Uniqueness**: a conjugate heat flow satisfying source (c) is the self-similar flow. -/
theorem eq_flow_of_map_psi (ν : F.ConjugateHeatFlow)
    (hν : ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
      (ν.probability t : Measure (F.Slice t)).map (S.psi c hc0 hc1 t) =
        ν.probability (hI.scaledTime c hc0 hc1 t)) :
    ν = S.flow hF hne :=
  S.eq_flow_of_map_psi_half hF hne ν fun t => hν _ _ _ t

/-- The self-similar flow does not depend on the nonempty slice or the concentration constant. -/
theorem flow_eq_flow {H' : ℝ≥0} (hF' : F.IsHConcentrated H') {t₁ : I}
    (hne' : Nonempty (F.Slice t₁)) : S.flow hF hne = S.flow hF' hne' :=
  S.eq_flow_of_map_psi hF' hne' _ (S.map_psi_flow hF hne)

include hF S in
/-- **Journal Proposition 3.43, reverse direction (existence and uniqueness).** An `H`-concentrated
metric flow over a soliton time set, with self-similarities satisfying (a), (b) and one nonempty
slice, has a unique conjugate heat flow with finite first moments satisfying (c) at every scale. -/
theorem existsUnique_conjugateHeatFlow {t₀ : I} (hne : Nonempty (F.Slice t₀)) :
    ∃! μ : F.ConjugateHeatFlow,
      (∀ (t : I) (x : F.Slice t),
        wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure (μ.probability t) ≠ ∞) ∧
      ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
        (μ.probability t : Measure (F.Slice t)).map (S.psi c hc0 hc1 t) =
          μ.probability (hI.scaledTime c hc0 hc1 t) :=
  ⟨S.flow hF hne, ⟨S.wassersteinOnePrimal_dirac_flow_ne_top hF hne, S.map_psi_flow hF hne⟩,
    fun ν hν => S.eq_flow_of_map_psi hF hne ν hν.2⟩

/-! ### The normalized metric soliton model -/

/-- The model slice map `𝒳_t → (𝒳_{t₀}, |t₀|^{-1/2} d_{t₀})`, onto the model scaled by `√|t|`:
the transfer to the base time. -/
def modelSlice (t₀ t : I) :
    F.Slice t ≃ᵢ ScaledMetric (solitonScale t) (NormalizedSlice hI F t₀) where
  toEquiv := (S.transfer t t₀).trans
    ((NormalizedSlice.equiv hI F t₀).trans (ScaledMetric.equiv _ _))
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    change (solitonScale t : ℝ) * dist (NormalizedSlice.mk hI F t₀ (S.transfer t t₀ x))
      (NormalizedSlice.mk hI F t₀ (S.transfer t t₀ y)) = dist x y
    rw [NormalizedSlice.dist_mk]
    have h₀ : (solitonScale t₀ : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (solitonScale_pos (hI.neg t₀.2)).ne'
    rw [← mul_assoc, mul_comm (solitonScale t : ℝ), mul_assoc,
      S.solitonScale_mul_dist_transfer, ← mul_assoc, inv_mul_cancel₀ h₀, one_mul]

theorem modelSlice_apply_val (t₀ t : I) (x : F.Slice t) :
    (S.modelSlice t₀ t x).val = NormalizedSlice.mk hI F t₀ (S.transfer t t₀ x) := rfl

private theorem kernel_transfer_congr {t₀ a b : I} (hab : a = b) (ha : t₀ ≤ a) (hb : t₀ ≤ b)
    {t : I} (x : F.Slice t) :
    F.kernel t₀ a ha (S.transfer t a x) = F.kernel t₀ b hb (S.transfer t b x) := by
  subst hab
  rfl

/-- **The normalized metric soliton model** of the self-similar flow, at a base time `t₀`. It is
built from the source data with the corrections P1–P3:
- the model space is `(𝒳_{t₀}, |t₀|^{-1/2} d_{t₀})` (`NormalizedSlice`);
- the slice maps are the transfers to `t₀`;
- the potential is `μ_{t₀}`;
- the model measure at `σ ≥ 0` is `ν_{T(y); t₀}`, where `T` is the transfer from `t₀` to the later
  time `e^{-σ} t₀`. -/
def model : SolitonModel hI F (S.flow hF hne) (NormalizedSlice hI F t₀) where
  slice := S.modelSlice t₀
  potential := ((S.flow hF hne).probability t₀).map (NormalizedSlice.mk hI F t₀)
  map_probability t := by
    rw [ProbabilityMeasure.toMeasure_map, ← S.map_transfer_flow hF hne t t₀,
      Measure.map_map (NormalizedSlice.measurable_mk hI F t₀) (S.measurable_transfer t t₀)]
    rfl
  measure σ hσ y := (F.kernelProbability t₀ (hI.modelTime t₀ σ hσ) (hI.le_modelTime t₀ σ hσ)
    (S.transfer t₀ _ (NormalizedSlice.val hI F t₀ y))).map (NormalizedSlice.mk hI F t₀)
  map_kernel s t hst x := by
    have hs0 := hI.neg s.2
    have ht0 := hI.neg t.2
    have h₀ := hI.neg t₀.2
    have hsne : (s : ℝ) ≠ 0 := hs0.ne
    have hpos : 0 < (t : ℝ) / s := div_pos_of_neg_of_neg ht0 hs0
    have hle : (t : ℝ) / s ≤ 1 := (div_le_one_of_neg hs0).mpr hst
    let t' : I := ⟨t₀ * (t / s), hI.Ico_subset t₀.2 ⟨by nlinarith, by nlinarith⟩⟩
    have ht' : t₀ ≤ t' := by
      change (t₀ : ℝ) ≤ t₀ * (t / s)
      nlinarith
    have hτ : t' = hI.modelTime t₀ _ (log_div_nonneg_of_le_of_neg hst ht0) := by
      apply Subtype.ext
      change (t₀ : ℝ) * (t / s) = exp (-log (s / t)) * t₀
      rw [exp_neg, exp_log (div_pos_of_neg_of_neg hs0 ht0), inv_div]
      ring
    have hr : (t₀ : ℝ) * t = s * t' := by
      change (t₀ : ℝ) * t = s * (t₀ * (t / s))
      field_simp
    change (F.kernel s t hst x).map (NormalizedSlice.mk hI F t₀ ∘ S.transfer s t₀) =
      (F.kernel t₀ _ _ (S.transfer t₀ _ (S.transfer t t₀ x))).map (NormalizedSlice.mk hI F t₀)
    rw [← Measure.map_map (NormalizedSlice.measurable_mk hI F t₀) (S.measurable_transfer s t₀),
      S.map_transfer_kernel hst ht' hr, transfer_transfer,
      S.kernel_transfer_congr hτ ht' (hI.le_modelTime _ _ _)]

/-- The model's slice maps are the transfers to the base time. -/
theorem model_phi (t : I) (x : F.Slice t) :
    (S.model hF hne).phi t x = NormalizedSlice.mk hI F t₀ (S.transfer t t₀ x) := rfl

/-- The model measures are backward kernels at the base time (correction P3). -/
theorem model_measure_apply (σ : ℝ) (hσ : 0 ≤ σ) (y : F.Slice t₀) :
    ((S.model hF hne).measure σ hσ (NormalizedSlice.mk hI F t₀ y) : Measure _) =
      (F.kernel t₀ (hI.modelTime t₀ σ hσ) (hI.le_modelTime t₀ σ hσ)
        (S.transfer t₀ _ y)).map (NormalizedSlice.mk hI F t₀) := rfl

/-- **Realization**: the model's maps `ψ_λ` are the given self-similarities. -/
theorem model_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x : F.Slice t) :
    (S.model hF hne).psi c hc0 hc1 t x = S.psi c hc0 hc1 t x := by
  apply (S.model hF hne).phi_injective
  rw [SolitonModel.phi_psi, model_phi, model_phi, S.psi_eq_forward,
    ← S.transfer_of_le (hI.le_scaledTime c hc0 hc1 t), transfer_transfer]

include hF S in
/-- **Journal Proposition 3.43, reverse direction**: the self-similar conjugate heat flow makes `𝒳`
a metric soliton. -/
theorem isMetricSoliton_flow : IsMetricSoliton F (S.flow hF hne) :=
  ⟨hI, _, _, _, _, ⟨S.model hF hne⟩⟩

end SelfSimilarity

end MetricFlow

end Bamler
