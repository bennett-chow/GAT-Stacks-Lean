/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteApproximation
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Approximation by probabilities of bounded density

A probability measure with finite first moment is approximated in primal
Wasserstein distance by probability measures whose density with respect to a
fixed full-support probability measure is bounded.

The construction first replaces the measure by its pushforward under a simple
function, using absolute continuity of the first-moment integral. Each of the
finitely many atoms is then smeared over a small ball, using the normalized
restriction of the reference probability to that ball. Full support makes every
ball mass positive. The balls may overlap, and no disjointness is needed.
Completeness enters only through the triangle inequality for primal transport,
which glues couplings on a standard Borel space.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- A probability measure with finite first moment about one point is approximated
in primal transport by its pushforward under a simple function. -/
theorem exists_simpleFunc_wassersteinOnePrimal_map_lt
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {x₀ : X}
    (hμ : ∫⁻ x, edist x₀ x ∂(μ : Measure X) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f : SimpleFunc X X, wassersteinOnePrimal μ (μ.map f) < ε := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt hμ (ENNReal.half_pos hε.ne').ne'
  obtain ⟨t, -, ht0, htε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε.ne')
  obtain ⟨f, U, hU, -, hUc, hnear, hfar, -⟩ :=
    exists_simpleFunc_approximation μ x₀ t (ENNReal.ofReal_pos.mp ht0) δ hδ
  refine ⟨f, ?_⟩
  have hUm : MeasurableSet U := hU.measurableSet
  calc
    _ ≤ ∫⁻ x, edist x (f x) ∂(μ : Measure X) := wassersteinOnePrimal_map_self_le μ f.measurable
    _ = (∫⁻ x in U, edist x (f x) ∂(μ : Measure X)) +
        ∫⁻ x in Uᶜ, edist x (f x) ∂(μ : Measure X) := (lintegral_add_compl _ hUm).symm
    _ ≤ ENNReal.ofReal t + ∫⁻ x in Uᶜ, edist x₀ x ∂(μ : Measure X) := by
      gcongr ?_ + ?_
      · calc
          _ ≤ ∫⁻ _ in U, ENNReal.ofReal t ∂(μ : Measure X) :=
            setLIntegral_mono measurable_const fun x hx => by
              rw [edist_dist]
              exact ENNReal.ofReal_le_ofReal (hnear x hx)
          _ = ENNReal.ofReal t * (μ : Measure X) U := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal t := mul_le_of_le_one_right' prob_le_one
      · exact (setLIntegral_congr_fun hUm.compl fun x hx => by rw [hfar x hx, edist_comm]).le
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add htε (hsmall _ hUc)
    _ = ε := ENNReal.add_halves ε

/-- Smearing the atoms of a simple pushforward over balls of radius `r` gives a
probability measure with bounded density with respect to a full-support
probability measure, within primal transport distance `r`. -/
theorem exists_le_smul_wassersteinOnePrimal_map_simpleFunc_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (μ ν : ProbabilityMeasure X) (hν : (ν : Measure X).support = univ)
    (f : SimpleFunc X X) {r : ℝ} (hr : 0 < r) :
    ∃ (μ' : ProbabilityMeasure X) (a : ℝ≥0∞), a ≠ ∞ ∧
      (μ' : Measure X) ≤ a • (ν : Measure X) ∧
      wassersteinOnePrimal (μ.map f) μ' ≤ ENNReal.ofReal r := by
  have hpos (y : X) : (ν : Measure X) (Metric.ball y r) ≠ 0 :=
    ((Measure.mem_support_iff_forall y).mp (hν ▸ mem_univ y) _
      (Metric.ball_mem_nhds y hr)).ne'
  let ρ : X → Measure X := fun y =>
    ((ν : Measure X) (Metric.ball y r))⁻¹ • (ν : Measure X).restrict (Metric.ball y r)
  have hρ (y : X) : IsProbabilityMeasure (ρ y) := by
    constructor
    simp only [ρ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hpos y) (measure_ne_top _ _)
  let κ : Kernel X X := ⟨fun x => ρ (f x), (f.map ρ).measurable⟩
  have : IsMarkovKernel κ := ⟨fun x => hρ (f x)⟩
  let a : ℝ≥0∞ := ∑ y ∈ f.range, ((ν : Measure X) (Metric.ball y r))⁻¹
  let μ' : ProbabilityMeasure X := ⟨κ ∘ₘ (μ : Measure X), inferInstance⟩
  refine ⟨μ', a, ?_, ?_, ?_⟩
  · exact ENNReal.sum_ne_top.mpr fun y _ => ENNReal.inv_ne_top.mpr (hpos y)
  · refine Measure.le_iff.mpr fun s hs => ?_
    change (κ ∘ₘ (μ : Measure X)) s ≤ (a • (ν : Measure X)) s
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ ∫⁻ _, a * (ν : Measure X) s ∂(μ : Measure X) := lintegral_mono fun x => ?_
      _ = a * (ν : Measure X) s := by simp
    change ρ (f x) s ≤ _
    simp only [ρ, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact mul_le_mul' (Finset.single_le_sum
        (f := fun y => ((ν : Measure X) (Metric.ball y r))⁻¹) (fun _ _ => zero_le)
        (f.mem_range_self x))
      (measure_mono inter_subset_left)
  · have hc : ((μ : Measure X) ⊗ₘ κ).IsCoupling (μ : Measure X) (κ ∘ₘ (μ : Measure X)) :=
      ⟨Measure.fst_compProd _ _, Measure.snd_compProd _ _⟩
    have hq := hc.map f.measurable measurable_id
    rw [Measure.map_id] at hq
    calc
      _ ≤ ∫⁻ p, edist p.1 p.2 ∂((μ : Measure X) ⊗ₘ κ).map (Prod.map f id) :=
        wassersteinOnePrimal_le_cost (μ.map f) μ' hq
      _ = ∫⁻ p, edist (f p.1) p.2 ∂((μ : Measure X) ⊗ₘ κ) :=
        lintegral_map measurable_edist (f.measurable.prodMap measurable_id)
      _ = ∫⁻ x, ∫⁻ z, edist (f x) z ∂κ x ∂(μ : Measure X) :=
        Measure.lintegral_compProd ((f.measurable.comp measurable_fst).edist measurable_snd)
      _ ≤ ∫⁻ _, ENNReal.ofReal r ∂(μ : Measure X) := lintegral_mono fun x => ?_
      _ = ENNReal.ofReal r := by simp
    have hball : ∀ᵐ z ∂(ν : Measure X).restrict (Metric.ball (f x) r),
        z ∈ Metric.ball (f x) r := ae_restrict_mem Metric.isOpen_ball.measurableSet
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal r ∂κ x := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_smul_measure hball ((ν : Measure X) (Metric.ball (f x) r))⁻¹]
          with z hz
        rw [edist_dist, dist_comm]
        exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hz).le
      _ = ENNReal.ofReal r := by simp

/-- **Bounded-density approximation.** On a complete separable metric space,
every probability measure with finite first moment is approximated in primal
Wasserstein distance by probability measures with bounded density with respect
to a fixed full-support probability measure. -/
theorem exists_le_smul_wassersteinOnePrimal_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : ProbabilityMeasure X) (hν : (ν : Measure X).support = univ)
    {x₀ : X} (hμ : wassersteinOnePrimal μ (Measure.dirac x₀).toProbabilityMeasure ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (μ' : ProbabilityMeasure X) (a : ℝ≥0∞), a ≠ ∞ ∧
      (μ' : Measure X) ≤ a • (ν : Measure X) ∧ wassersteinOnePrimal μ μ' < ε := by
  have hmom : ∫⁻ x, edist x₀ x ∂(μ : Measure X) ≠ ∞ := by
    rwa [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac] at hμ
  obtain ⟨f, hf⟩ :=
    exists_simpleFunc_wassersteinOnePrimal_map_lt μ hmom (ENNReal.half_pos hε.ne')
  obtain ⟨t, -, ht0, htε⟩ := ENNReal.lt_iff_exists_real_btwn.mp (ENNReal.half_pos hε.ne')
  obtain ⟨μ', a, ha, hle, hW⟩ :=
    exists_le_smul_wassersteinOnePrimal_map_simpleFunc_le μ ν hν f (ENNReal.ofReal_pos.mp ht0)
  refine ⟨μ', a, ha, hle, ?_⟩
  calc
    _ ≤ wassersteinOnePrimal μ (μ.map f) + wassersteinOnePrimal (μ.map f) μ' :=
      wassersteinOnePrimal_triangle _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hf (hW.trans_lt htε)
    _ = ε := ENNReal.add_halves ε

end MeasureTheory.ProbabilityMeasure
