/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashVarianceTightness

/-! # Convergence of expectations from local probability transfer and uniform variance

In a Ricci flow the centered potential variance bound does not depend on the pointed
Nash entropy. Reciprocal weights first bound the means, after which a quadratic
upper bound for the discarded negative tail allows lower approximation.
-/
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
noncomputable section
namespace BryantBlueprint

private theorem integrable_reciprocalWeight {Z : Type*} [MeasurableSpace Z]
    (ρ : ProbabilityMeasure Z) (u : Z → ℝ)
      (hu : AEMeasurable u ρ.toMeasure) : Integrable (reciprocalWeight ∘ u) ρ.toMeasure :=
    Integrable.of_bound (continuous_reciprocalWeight.measurable.comp_aemeasurable hu
      |>.aestronglyMeasurable) 1 (Eventually.of_forall fun z => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos (u z))]
      exact reciprocalWeight_le_one _)

/-- One-sided convergence of means from lower convergence of continuous tests bounded
below and an eventual uniform centered variance bound. The measures can vary freely. -/
theorem eventually_integral_gt_of_variance_transfer
    {X : Type*} [MeasurableSpace X] {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (ν : ProbabilityMeasure X) (μ : ∀ i, ProbabilityMeasure (Y i))
    (f : X → ℝ) (w : ∀ i, Y i → ℝ) (hf : Integrable f ν.toMeasure)
    (hw : ∀ i, MemLp (w i) 2 (μ i).toMeasure) {V : ℝ}
    (hV : ∀ᶠ i in atTop, variance (w i) (μ i).toMeasure ≤ V)
    (htransfer : ∀ G : ℝ → ℝ, Continuous G → (∃ b, ∀ t, b ≤ G t) →
      Integrable (G ∘ f) ν.toMeasure → (∀ i, Integrable (G ∘ w i) (μ i).toMeasure) →
      ∀ q < ∫ x, G (f x) ∂ν, ∀ᶠ i in atTop, q < ∫ y, G (w i y) ∂μ i)
    {q : ℝ} (hq : q < ∫ x, f x ∂ν) : ∀ᶠ i in atTop, q < ∫ y, w i y ∂μ i := by
  let η := (∫ x, reciprocalWeight (f x) ∂ν) / 2
  have hpos := integral_reciprocalWeight_pos ν hf.aemeasurable
  have hη : 0 < η := half_pos hpos
  have hr := htransfer reciprocalWeight continuous_reciprocalWeight
    ⟨0,fun t => (reciprocalWeight_pos t).le⟩ (integrable_reciprocalWeight ν f hf.aemeasurable)
    (fun i => integrable_reciprocalWeight (μ i) (w i) (hw i).aemeasurable) η (half_lt_self hpos)
  let C := (2+V)/η
  let B := V+C^2
  have hu : ∀ᶠ i in atTop, (∫ y, (w i y)^2 ∂μ i) ≤ B := by
    filter_upwards [hr,hV] with i hi hv
    have hm := abs_integral_le_of_reciprocalWeight_variance (μ i) (w i) (hw i) hη hi.le hv
    change |∫ y, w i y ∂μ i| ≤ C at hm
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hm)).mpr hm
    rw [sq_abs] at hsq
    have hh := variance_eq_sub (hw i)
    change variance (w i) (μ i).toMeasure = (∫ y, (w i y)^2 ∂μ i) - _ at hh
    change _ ≤ V+C^2
    linarith only [hh,hsq,hv]
  obtain ⟨q',hhq,hq'⟩ := exists_between hq
  let A := (max B 0 + 1)/(q'-q)
  have hA : 0 < A := div_pos (by positivity) (sub_pos.mpr hhq)
  have hBA : B < (q'-q)*A := by
    dsimp only [A]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hhq.ne')]
    linarith [le_max_left B 0]
  let G := fun t : ℝ => max (-A) t
  have hiG : Integrable (G ∘ f) ν.toMeasure := (integrable_const (-A)).sup hf
  have hiG' (i : ℕ) : Integrable (G ∘ w i) (μ i).toMeasure :=
    (integrable_const (-A)).sup ((hw i).integrable (by norm_num))
  have hqG := hq'.trans_le (integral_mono hf hiG (fun x => le_max_right (-A) (f x)))
  have ht := htransfer G (continuous_const.max continuous_id) ⟨-A,fun _ => le_max_left ..⟩
    hiG hiG' q' hqG
  filter_upwards [ht,hu] with i hi hu
  have hpoint (t : ℝ) : G t ≤ t+t^2/A := by
    apply max_le _ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hA.le))
    by_cases h : -A ≤ t
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hA.le))
    · have hh : 0 ≤ (-t-A)*(-t) := mul_nonneg (by linarith) (by linarith)
      have h' : -t ≤ t^2/A := (le_div_iff₀ hA).mpr (by nlinarith only [hh])
      linarith only [h',hA]
  have hiw := (hw i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsq := (hw i).integrable_sq
  have hlin := hi.trans_le (integral_mono (hiG' i) (hiw.add (hsq.div_const A))
    (fun y => hpoint (w i y)))
  change q' < ∫ y, w i y+(w i y)^2/A ∂μ i at hlin
  rw [integral_add hiw (hsq.div_const A),integral_div] at hlin
  have herr := (div_lt_iff₀ hA).mpr hBA
  linarith only [hlin,(div_le_div_of_nonneg_right hu hA.le).trans_lt herr]

end BryantBlueprint
