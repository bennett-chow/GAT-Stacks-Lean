/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashVarianceTightness

/-! # Two bounded tests detecting a one-sided mean bound

First a positive reciprocal weight and the centered variance bound control the second
moment. A capped positive part then detects every strict lower bound for the target
mean. Only bounded nonnegative tests are required of any intermediate heat laws. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
universe u v
namespace BryantBlueprint

/-- A bounded nonnegative continuous test with a strict threshold. -/
structure BoundedPotentialTest where
  test : ℝ → ℝ
  continuous : Continuous test
  nonneg : ∀ t, 0 ≤ test t
  bounded : ∃ C, ∀ t, test t ≤ C
  threshold : ℝ

theorem BoundedPotentialTest.integrable_comp {X : Type*} [MeasurableSpace X]
    (G : BoundedPotentialTest) (ν : ProbabilityMeasure X) {f : X → ℝ}
    (hf : AEMeasurable f ν.toMeasure) : Integrable (G.test ∘ f) ν.toMeasure := by
  obtain ⟨C,hC⟩ := G.bounded
  apply Integrable.of_bound (G.continuous.measurable.comp_aemeasurable hf).aestronglyMeasurable C
  exact Eventually.of_forall fun x => by
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (G.nonneg _)]
    exact hC _

/-- Two bounded continuous nonnegative tests on the line detect any strict lower
bound of an integrable target mean among all square-integrable laws of bounded variance. -/
theorem exists_two_bounded_potential_tests {X : Type u} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (f : X → ℝ) (hf : Integrable f ν.toMeasure)
    (V : ℝ) {q : ℝ} (hq : q < ∫ x, f x ∂ν) :
    ∃ G H : BoundedPotentialTest, 0 < G.threshold ∧ (0 ≤ q → 0 < H.threshold) ∧
      (G.threshold < ∫ x, G.test (f x) ∂ν) ∧ (H.threshold < ∫ x, H.test (f x) ∂ν) ∧
      ∀ {Y : Type v} [MeasurableSpace Y] (μ : ProbabilityMeasure Y) (w : Y → ℝ),
        MemLp w 2 μ.toMeasure → variance w μ.toMeasure ≤ V →
        G.threshold < (∫ y, G.test (w y) ∂μ) → H.threshold < (∫ y, H.test (w y) ∂μ) →
        q < ∫ y, w y ∂μ := by
  let η := (∫ x, reciprocalWeight (f x) ∂ν) / 2
  have hpos := integral_reciprocalWeight_pos ν hf.aemeasurable
  have hη : 0 < η := half_pos hpos
  let G : BoundedPotentialTest :=
    ⟨reciprocalWeight, continuous_reciprocalWeight, fun t => (reciprocalWeight_pos t).le,
      ⟨1, reciprocalWeight_le_one⟩, η⟩
  let C := (2+V)/η
  let B := V+C^2
  obtain ⟨q', hqq', hq'⟩ := exists_between hq
  let A := (max B 0 + 1)/(q'-q)
  have hA : 0 < A := div_pos (by positivity) (sub_pos.mpr hqq')
  have hBA : B < (q'-q)*A := by
    dsimp only [A]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hqq'.ne')]
    linarith [le_max_left B 0]
  let h (t : ℝ) := max 0 (A+t)
  have hh : Continuous h := continuous_const.max (continuous_const.add continuous_id)
  have hhi : Integrable (fun x => h (f x)) ν.toMeasure :=
    (integrable_const 0).sup ((integrable_const A).add hf)
  have hp (t : ℝ) : 0 ≤ h t := le_max_left ..
  have hlim : Tendsto (fun U : ℝ => ∫ x, min (max 0 U) (h (f x)) ∂ν) atTop
      (𝓝 (∫ x, h (f x) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => h (f x))
    · exact Eventually.of_forall fun U =>
        ((integrable_const (max 0 U)).inf hhi).aestronglyMeasurable
    · exact Eventually.of_forall fun U => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_left ..) (hp _))]
        exact min_le_right ..
    · exact hhi
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (h (f x))] with U hU
      exact (min_eq_right (hU.trans (le_max_right 0 U))).symm
  have hbelow : A+q' < ∫ x, h (f x) ∂ν := by
    have hm := integral_mono ((integrable_const A).add hf) hhi (fun x => le_max_right 0 (A+f x))
    change (∫ x, A+f x ∂ν) ≤ _ at hm
    rw [integral_add (integrable_const A) hf,integral_const,probReal_univ,one_smul] at hm
    linarith only [hm,hq']
  obtain ⟨U,hU⟩ := (hlim.eventually_const_lt hbelow).exists
  let H : BoundedPotentialTest :=
    ⟨fun t => min (max 0 U) (h t), continuous_const.min hh,
      fun t => le_min (le_max_left ..) (hp t), ⟨max 0 U, fun _ => min_le_left ..⟩, A+q'⟩
  refine ⟨G,H,hη,fun hq₀ => add_pos hA (hq₀.trans_lt hqq'),half_lt_self hpos,hU,?_⟩
  intro Y mY μ w hw hv hg hh'
  have hm := abs_integral_le_of_reciprocalWeight_variance μ w hw hη hg.le hv
  change |∫ y, w y ∂μ| ≤ C at hm
  have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hm)).mpr hm
  rw [sq_abs] at hsq
  have hhvar := variance_eq_sub hw
  change variance w μ.toMeasure = (∫ y, (w y)^2 ∂μ) - _ at hhvar
  have hu : (∫ y, (w y)^2 ∂μ) ≤ B := by
    change _ ≤ V+C^2
    linarith only [hhvar,hsq,hv]
  have hpoint (t : ℝ) : H.test t ≤ A+t+t^2/A := by
    apply (min_le_right (max 0 U) (h t)).trans
    apply max_le _ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hA.le))
    rw [← mul_nonneg_iff_of_pos_right hA]
    field_simp
    nlinarith only [sq_nonneg (2*t+A),sq_nonneg A]
  have hiw := hw.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h₂ := hw.integrable_sq
  have ha : Integrable (fun y => A + w y) μ.toMeasure := (integrable_const A).add hiw
  have hlin := hh'.trans_le (integral_mono (H.integrable_comp μ hw.aemeasurable)
    (ha.add (h₂.div_const A)) (fun y => hpoint (w y)))
  change A+q' < ∫ y, A+w y+(w y)^2/A ∂μ at hlin
  rw [integral_add ha (h₂.div_const A),integral_div,integral_add (integrable_const A) hiw,
    integral_const,probReal_univ,one_smul] at hlin
  have herr := (div_lt_iff₀ hA).mpr hBA
  linarith only [hlin,(div_le_div_of_nonneg_right hu hA.le).trans_lt herr]

end BryantBlueprint
