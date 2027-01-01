/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IntrinsicLimitBallMass
import RicciFlow.Bamler.MetricFlow.IntrinsicLimitExamples
import RicciFlow.Bamler.MetricFlow.StarDimensionCounterexample

/-!
# Journal Theorem 8.3 as printed: a heavy-tailed pair and the Gaussian pair

Consumers of `MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` (journal
Theorem 8.3 as printed, without the moment hypothesis `hmom` of the first form
`MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom`).

**A heavy-tailed pair** (`MetricFlowPair.HeavyTail.heavyPair`). The Euclidean flow on `ℝⁿ⁺¹`
over `[-1, 0]` (journal Example 3.48) with the conjugate heat flow
`μ_s = N(0, 2(1 - s) I) * λ`, the backward heat flow from time `1` of the heavy-tailed law
`λ = ∑ₖ 2^{-(k+1)} δ_{2^{k+1} e₀}` on the first axis. Each `μ_s` has full support, so this is a
metric flow pair defined at every time; each `μ_s` has infinite first moment about every point
(Jensen for the heat measures), so `d_{W₁}(μ_s, δ_{x₀}) = ∞` for every time `s` and every point
`x₀`. Hence the moment hypothesis `hmom` FAILS (its exceptional set is all of `[-1, 0]`), while
every hypothesis of the printed theorem holds for the constant sequence: the flows are
`4(n + 1)`-concentrated and intrinsic, and the constant sequence converges on compact
time-intervals. The printed theorem applies (`heavyPair_const_isAlmostAlwaysIntrinsic`); the
first form does not.

**The Gaussian pair** (`gaussPair_const_isAlmostAlwaysIntrinsic'`): the existing consumer of
`IntrinsicLimitExamples`, rerun through the printed theorem, in both forms; no moment
verification is needed.

The heavy-tailed law on the line and its infinite first moment are those of the
`dim_H* ≤ dim_M*` counterexample (`MetricFlow.ResurrectionFlow.heavyLaw`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The first moment of a heat measure about `x₀` is at least the distance from `x₀` to its
center (Jensen: the heat measure has mean equal to its center). -/
theorem edist_le_lintegral_edist_gaussianHeatMeasure (τ : ℝ≥0) (x₀ x : E) :
    edist x₀ x ≤ ∫⁻ z, edist x₀ z ∂gaussianHeatMeasure τ x := by
  have hmean : ∫ z, (z - x₀) ∂gaussianHeatMeasure τ x = x - x₀ := by
    rw [gaussianHeatMeasure, integral_map (by fun_prop) (by fun_prop)]
    have hfun : (fun v : E => x + Real.sqrt (2 * τ) • v - x₀) =
        fun v => (x - x₀) + Real.sqrt (2 * τ) • v := by
      funext v
      abel
    have hint : Integrable (fun v : E => Real.sqrt (2 * τ) • v) (stdGaussian E) :=
      (IsGaussian.integrable_id (μ := stdGaussian E)).smul (Real.sqrt (2 * τ))
    rw [hfun, integral_add (integrable_const _) hint, integral_const, integral_smul,
      integral_id_stdGaussian]
    simp
  calc edist x₀ x = ‖x - x₀‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]
    _ = ‖∫ z, (z - x₀) ∂gaussianHeatMeasure τ x‖ₑ := by rw [hmean]
    _ ≤ ∫⁻ z, ‖z - x₀‖ₑ ∂gaussianHeatMeasure τ x := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ z, edist x₀ z ∂gaussianHeatMeasure τ x := by
      simp_rw [edist_comm x₀, edist_eq_enorm_sub]

end ProbabilityTheory

namespace Bamler.MetricFlowPair.HeavyTail

open Bamler MetricFlow MetricFlowPair

variable (n : ℕ)

/-- The first coordinate axis of `ℝⁿ⁺¹` is an isometric copy of the line. -/
theorem isometry_single : Isometry (EuclideanSpace.single (0 : Fin (n + 1)) : ℝ → _) :=
  Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ => ℝ) 0 a b

/-- The heavy-tailed law `λ = ∑ₖ 2^{-(k+1)} δ_{2^{k+1} e₀}` on the first axis of `ℝⁿ⁺¹`: the
image of the heavy-tailed law on the line. -/
def heavyAxisLaw : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  ResurrectionFlow.heavyLaw.map (EuclideanSpace.single 0)

/-- The heavy-tailed axis law is a probability measure. -/
instance isProbabilityMeasure_heavyAxisLaw : IsProbabilityMeasure (heavyAxisLaw n) := by
  unfold heavyAxisLaw
  infer_instance

/-- The heavy-tailed axis law has infinite first moment about every point. -/
theorem lintegral_edist_heavyAxisLaw (x₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫⁻ z, edist x₀ z ∂heavyAxisLaw n = ∞ := by
  rw [heavyAxisLaw, lintegral_map (by fun_prop) (isometry_single n).continuous.measurable]
  refine top_le_iff.1 ?_
  rw [← ResurrectionFlow.lintegral_edist_heavyLaw (x₀ 0)]
  refine lintegral_mono fun r => ?_
  calc edist (x₀ 0) r = edist (x₀ 0) ((EuclideanSpace.single (0 : Fin (n + 1)) r) 0) := by
        simp
    _ ≤ edist x₀ (EuclideanSpace.single 0 r) := PiLp.edist_apply_le _ _ 0

/-- The backward heat flow of the heavy-tailed axis law has full support after positive time. -/
theorem support_gaussianHeatKernel_comp_heavyAxisLaw {τ : ℝ≥0} (hτ : 0 < τ) :
    (gaussianHeatKernel τ ∘ₘ heavyAxisLaw n).support = univ := by
  have : (gaussianHeatKernel τ ∘ₘ heavyAxisLaw n).IsOpenPosMeasure := by
    refine ⟨fun U hU hne h0 => ?_⟩
    rw [Measure.bind_apply hU.measurableSet (Kernel.aemeasurable _),
      lintegral_eq_zero_iff (Kernel.measurable_coe _ hU.measurableSet)] at h0
    have hall : ∀ x, gaussianHeatKernel τ x U ≠ 0 := fun x => by
      rw [gaussianHeatKernel_apply]
      exact (isOpenPosMeasure_gaussianHeatMeasure hτ x).open_pos U hU hne
    obtain ⟨x, hx⟩ := h0.exists
    exact hall x hx
  exact Measure.support_eq_univ

/-- The backward heat flow of the heavy-tailed axis law has infinite first moment about every
point at every time. -/
theorem lintegral_edist_gaussianHeatKernel_comp_heavyAxisLaw (τ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫⁻ z, edist x₀ z ∂(gaussianHeatKernel τ ∘ₘ heavyAxisLaw n) = ∞ := by
  rw [Measure.lintegral_bind (Kernel.measurable _).aemeasurable
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin (n + 1)) => edist x₀ z).aemeasurable]
  refine top_le_iff.1 ?_
  rw [← lintegral_edist_heavyAxisLaw n x₀]
  exact lintegral_mono fun w => edist_le_lintegral_edist_gaussianHeatMeasure _ x₀ w

/-- The heavy-tailed conjugate heat flow `μ_s = N(0, 2(1 - s) I) * λ` of the Euclidean flow on
`ℝⁿ⁺¹` over times not after `1`: the backward heat flow from time `1` of the heavy-tailed axis
law. -/
def heavyConjugate (I : Set ℝ) (hI : ∀ s ∈ I, s ≤ 1) :
    (euclideanFlow (n + 1) I).ConjugateHeatFlow where
  probability s := ⟨gaussianHeatKernel (E := EuclideanSpace ℝ (Fin (n + 1)))
      (Real.toNNReal (1 - s)) ∘ₘ heavyAxisLaw n,
    (inferInstance : IsProbabilityMeasure (gaussianHeatKernel (Real.toNNReal (1 - s)) ∘ₘ
      heavyAxisLaw n))⟩
  reproduction s t hst := by
    change gaussianHeatKernel (Real.toNNReal (1 - s)) ∘ₘ heavyAxisLaw n =
      gaussianHeatKernel (Real.toNNReal ((t : ℝ) - s)) ∘ₘ
        (gaussianHeatKernel (Real.toNNReal (1 - t)) ∘ₘ heavyAxisLaw n)
    rw [Measure.comp_assoc, gaussianHeatKernel_comp,
      ← Real.toNNReal_add (sub_nonneg.2 hst) (sub_nonneg.2 (hI t t.2)),
      show (t : ℝ) - s + (1 - t) = 1 - s by ring]

/-- **The heavy-tailed pair**: the Euclidean flow on `ℝⁿ⁺¹` over `[-1, 0]` with the heavy-tailed
conjugate heat flow, which has full support at every time. -/
def heavyPair : MetricFlowPair.{0} (Icc (-1 : ℝ) 0) :=
  ofConjugateHeatFlow (euclideanFlow (n + 1) (Icc (-1) 0))
    (heavyConjugate n (Icc (-1) 0) fun _ hs => hs.2.trans zero_le_one)
    fun s => support_gaussianHeatKernel_comp_heavyAxisLaw n
      (Real.toNNReal_pos.2 (by linarith [s.2.2]))

/-- The heavy-tailed pair is defined at every time of `[-1, 0]`. -/
theorem heavyPair_times : (heavyPair n).times = Icc (-1) 0 := rfl

/-- The heavy-tailed flow is `4(n + 1)`-concentrated (journal Example 3.48). -/
theorem heavyPair_isHConcentrated : (heavyPair n).flow.IsHConcentrated (4 * (n + 1)) :=
  euclideanFlow_isHConcentrated (n + 1) _ (by push_cast; rfl)

/-- The heavy-tailed flow is intrinsic at every time. -/
theorem heavyPair_isIntrinsic : (heavyPair n).flow.IsIntrinsic :=
  euclideanFlow_isIntrinsic (n + 1) _

/-- **The distinguished probabilities of the heavy-tailed pair have infinite first moment**: at
every time, their primal transport distance to every point mass is infinite. -/
theorem heavyPair_wassersteinOnePrimal_eq_top (t : (heavyPair n).times)
    (x₀ : (heavyPair n).flow.Slice t) :
    wassersteinOnePrimal ((heavyPair n).conjugate.probability t)
      (Measure.dirac x₀).toProbabilityMeasure = ∞ := by
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
  exact lintegral_edist_gaussianHeatKernel_comp_heavyAxisLaw n _ x₀

/-- **The moment hypothesis `hmom` of the first form of journal Theorem 8.3 fails** for the
heavy-tailed pair: its exceptional set is all of `[-1, 0]`, of measure one. -/
theorem heavyPair_not_hmom : volume (Subtype.val '' {t : (heavyPair n).times |
    ∀ x₀ : (heavyPair n).flow.Slice t, wassersteinOnePrimal ((heavyPair n).conjugate.probability t)
      (Measure.dirac x₀).toProbabilityMeasure = ∞}) = 1 := by
  have hset : {t : (heavyPair n).times | ∀ x₀ : (heavyPair n).flow.Slice t,
      wassersteinOnePrimal ((heavyPair n).conjugate.probability t)
        (Measure.dirac x₀).toProbabilityMeasure = ∞} = univ :=
    eq_univ_of_forall fun t => heavyPair_wassersteinOnePrimal_eq_top n t
  rw [hset, image_univ, Subtype.range_coe, heavyPair_times, Real.volume_Icc]
  norm_num

/-- **Journal Theorem 8.3 as printed, on the constant heavy-tailed sequence, where `hmom`
fails.** Every hypothesis of `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` holds for the
constant sequence of the heavy-tailed pair in its trivial correspondence (an interval limit
domain, convergence on compact time-intervals, `4(n + 1)`-concentration of all flows, almost
always intrinsic sources), while the moment hypothesis of the first form
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom` does not; the printed theorem gives
that the limit flow is almost always intrinsic. -/
theorem heavyPair_const_isAlmostAlwaysIntrinsic :
    (Icc (-1 : ℝ) 0).OrdConnected ∧
      ConvergesWithinOnCompacts (fun _ : Option ℕ => heavyPair n)
        ((Correspondence.constant (heavyPair n).flow Unit).reindex fun _ : Option ℕ => ())
        (heavyPair n).times ∧
      (heavyPair n).flow.IsHConcentrated (4 * (n + 1)) ∧
      (heavyPair n).flow.IsAlmostAlwaysIntrinsic ∧
      volume (Subtype.val '' {t : (heavyPair n).times |
        ∀ x₀ : (heavyPair n).flow.Slice t,
          wassersteinOnePrimal ((heavyPair n).conjugate.probability t)
            (Measure.dirac x₀).toProbabilityMeasure = ∞}) ≠ 0 ∧
      (heavyPair n).flow.IsAlmostAlwaysIntrinsic := by
  have hI : (Icc (-1 : ℝ) 0).OrdConnected := ordConnected_Icc
  have hconv := convergesWithinOnCompacts_const (heavyPair n)
  have hH := heavyPair_isHConcentrated n
  have hint := (heavyPair_isIntrinsic n).isAlmostAlwaysIntrinsic
  refine ⟨hI, hconv, hH, hint, ?_, hconv.isAlmostAlwaysIntrinsic hI (fun _ => hH)
    fun _ => hint⟩
  rw [heavyPair_not_hmom]
  exact one_ne_zero

/-- **Journal Theorem 8.3 with concentration of the limit derived, on the constant heavy-tailed
sequence.** Only the source flows are assumed `4(n + 1)`-concentrated; the ambient slices of the
trivial correspondence are separable; no moment hypothesis. -/
theorem heavyPair_const_isAlmostAlwaysIntrinsic_of_separable :
    (heavyPair n).flow.IsAlmostAlwaysIntrinsic := by
  have : ∀ t, SeparableSpace
      (((Correspondence.constant (heavyPair n).flow Unit).reindex
        fun _ : Option ℕ => ()).Space t) :=
    fun t => inferInstanceAs (SeparableSpace ((heavyPair n).flow.Slice t))
  exact (convergesWithinOnCompacts_const (heavyPair n)).isAlmostAlwaysIntrinsic_of_separable
    ordConnected_Icc (fun _ => heavyPair_isHConcentrated n)
    fun _ => (heavyPair_isIntrinsic n).isAlmostAlwaysIntrinsic

end Bamler.MetricFlowPair.HeavyTail

namespace Bamler.MetricFlowPair.EuclideanTangentLimit

open MetricFlow

/-- **Journal Theorem 8.3 as printed, on the constant sequence of the Gaussian pair**: the
consumer `gaussPair_const_isAlmostAlwaysIntrinsic` rerun through
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`, with no moment verification. -/
theorem gaussPair_const_isAlmostAlwaysIntrinsic' (n : ℕ) :
    (gaussPair n none).flow.IsAlmostAlwaysIntrinsic :=
  (convergesWithinOnCompacts_const (gaussPair n none)).isAlmostAlwaysIntrinsic ordConnected_Icc
    (fun _ => gaussPair_isHConcentrated n none)
    fun _ => (euclideanFlow_isIntrinsic n _).isAlmostAlwaysIntrinsic

/-- **Journal Theorem 8.3 with concentration of the limit derived, without a moment hypothesis,
on the constant Gaussian sequence.** -/
theorem gaussPair_const_isAlmostAlwaysIntrinsic_of_separable' (n : ℕ) :
    (gaussPair n none).flow.IsAlmostAlwaysIntrinsic := by
  have : ∀ t, SeparableSpace
      (((Correspondence.constant (gaussPair n none).flow Unit).reindex
        fun _ : Option ℕ => ()).Space t) :=
    fun t => inferInstanceAs (SeparableSpace ((gaussPair n none).flow.Slice t))
  exact (convergesWithinOnCompacts_const (gaussPair n none)).isAlmostAlwaysIntrinsic_of_separable
    ordConnected_Icc (fun _ => gaussPair_isHConcentrated n none)
    fun _ => (euclideanFlow_isIntrinsic n _).isAlmostAlwaysIntrinsic

end Bamler.MetricFlowPair.EuclideanTangentLimit
