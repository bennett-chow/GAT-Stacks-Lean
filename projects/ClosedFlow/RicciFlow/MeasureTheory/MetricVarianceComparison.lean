/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import RicciFlow.MeasureTheory.WassersteinOne.Product
import RicciFlow.MeasureTheory.Integral.ExtendedSecondMoment
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Metric variance and dual Wasserstein comparisons (ER-METRIC-variance)

All three headline inequalities use the canonical extended metric variance
and bounded-test dual distance. Extended Jensen and Minkowski keep infinity
visible throughout. Bounded spaces supply genuine squared-distance
integrability, finite variance and ordinary real corollaries.

Source: Bamler arXiv:2008.07093v3, Def_Variance and
Lem_Var_triangle_inequ_W_1_vs_Var; integrated prop:metric-variance-calculus.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- The extended L2 triangle inequality in square/half-power notation. -/
private theorem rpow_half_lintegral_sq_add_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, (f x + g x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) +
        (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  simpa only [Pi.add_apply, rpow_ofNat] using lintegral_Lp_add_le hf hg (by norm_num : (1 : ℝ) ≤ 2)

end ENNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Metric variance is the squared-distance integral under the actual independent product. -/
theorem metricVariance_eq_lintegral_prod (μ ν : Measure X) [SFinite ν] :
    metricVariance μ ν = ∫⁻ p : X × X, edist p.1 p.2 ^ 2 ∂μ.prod ν := by
  exact (lintegral_prod _ (measurable_edist.pow_const 2).aemeasurable).symm

/-- The bounded-test dual distance is bounded by the extended root metric variance. -/
theorem ProbabilityMeasure.wassersteinOne_le_rpow_half_metricVariance
    (μ ν : ProbabilityMeasure X) :
    ProbabilityMeasure.wassersteinOne μ ν ≤
      metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) := by
  have h := ProbabilityMeasure.wassersteinOne_le_lintegral_lintegral_edist μ ν
  rw [lintegral_lintegral_swap (μ := (ν : Measure X)) (ν := (μ : Measure X))
    (f := fun y x => edist x y) (measurable_snd.edist measurable_fst).aemeasurable] at h
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, edist x y ∂(ν : Measure X) ∂(μ : Measure X) := h
    _ = ∫⁻ p : X × X, edist p.1 p.2 ∂(μ : Measure X).prod (ν : Measure X) :=
      (lintegral_prod _ measurable_edist.aemeasurable).symm
    _ ≤ _ := by
      rw [metricVariance_eq_lintegral_prod]
      exact ENNReal.lintegral_le_rpow_half_lintegral_sq measurable_edist.aemeasurable

/-- Extended root metric variance satisfies the triangle inequality
through an independent sample. -/
theorem rpow_half_metricVariance_triangle (μ ξ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) ≤
      metricVariance (μ : Measure X) (ξ : Measure X) ^ (1 / 2 : ℝ) +
        metricVariance (ξ : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) := by
  let ρ := ((μ : Measure X).prod (ξ : Measure X)).prod (ν : Measure X)
  let f : (X × X) × X → ℝ≥0∞ := fun p => edist p.1.1 p.2
  let g : (X × X) × X → ℝ≥0∞ := fun p => edist p.1.1 p.1.2
  let h : (X × X) × X → ℝ≥0∞ := fun p => edist p.1.2 p.2
  have hf : Measurable f := measurable_fst.fst.edist measurable_snd
  have hg : Measurable g := measurable_fst.fst.edist measurable_fst.snd
  have hh : Measurable h := measurable_fst.snd.edist measurable_snd
  have hfint : (∫⁻ p, f p ^ 2 ∂ρ) = metricVariance (μ : Measure X) (ν : Measure X) := by
    rw [lintegral_prod _ (hf.pow_const 2).aemeasurable,
      lintegral_prod _ (hf.pow_const 2).lintegral_prod_right.aemeasurable]
    simp only [f, lintegral_const, measure_univ, mul_one, metricVariance]
  have hgint : (∫⁻ p, g p ^ 2 ∂ρ) = metricVariance (μ : Measure X) (ξ : Measure X) := by
    rw [lintegral_prod _ (hg.pow_const 2).aemeasurable]
    simp only [g, lintegral_const, measure_univ, mul_one]
    exact (metricVariance_eq_lintegral_prod _ _).symm
  have hhint : (∫⁻ p, h p ^ 2 ∂ρ) = metricVariance (ξ : Measure X) (ν : Measure X) := by
    rw [lintegral_prod _ (hh.pow_const 2).aemeasurable,
      lintegral_prod _ (hh.pow_const 2).lintegral_prod_right.aemeasurable]
    simp only [h, lintegral_const, measure_univ, mul_one, metricVariance]
  rw [← hfint, ← hgint, ← hhint]
  calc
    _ ≤ (∫⁻ p, (g p + h p) ^ 2 ∂ρ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun p =>
        pow_le_pow_left' (edist_triangle p.1.1 p.1.2 p.2) 2) (by norm_num)
    _ ≤ _ := ENNReal.rpow_half_lintegral_sq_add_le hg.aemeasurable hh.aemeasurable

/-- Root metric variance is controlled by dual distance and the two self-variances.
All arithmetic is extended nonnegative arithmetic; no finite-moment assumption is hidden. -/
theorem rpow_half_metricVariance_le_wassersteinOne_add (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) ≤
      ProbabilityMeasure.wassersteinOne μ ν +
        metricVariance (μ : Measure X) (μ : Measure X) ^ (1 / 2 : ℝ) +
        metricVariance (ν : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) := by
  let A : X → ℝ≥0∞ := fun x => ∫⁻ z, edist x z ∂(μ : Measure X)
  let B : X → ℝ≥0∞ := fun y => ∫⁻ z, edist z y ∂(ν : Measure X)
  let W := ProbabilityMeasure.wassersteinOne μ ν
  let ρ := (μ : Measure X).prod (ν : Measure X)
  have hA : Measurable A := measurable_edist.lintegral_prod_right
  have hB : Measurable B := measurable_edist.lintegral_prod_left
  have hA2 : (∫⁻ p : X × X, A p.1 ^ 2 ∂ρ) ≤ metricVariance (μ : Measure X) (μ : Measure X) := by
    rw [lintegral_prod (μ := (μ : Measure X)) (ν := (ν : Measure X))
      (fun p : X × X => A p.1 ^ 2) ((hA.comp measurable_fst).pow_const 2).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    exact lintegral_mono fun x => ENNReal.sq_lintegral_le_lintegral_sq
      (measurable_edist_right (x := x)).aemeasurable
  have hB2 : (∫⁻ p : X × X, B p.2 ^ 2 ∂ρ) ≤ metricVariance (ν : Measure X) (ν : Measure X) := by
    rw [lintegral_prod (μ := (μ : Measure X)) (ν := (ν : Measure X))
      (fun p : X × X => B p.2 ^ 2) ((hB.comp measurable_snd).pow_const 2).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have hb : (∫⁻ y, B y ^ 2 ∂(ν : Measure X)) ≤
        ∫⁻ y, ∫⁻ z, edist z y ^ 2 ∂(ν : Measure X) ∂(ν : Measure X) :=
      lintegral_mono fun y => ENNReal.sq_lintegral_le_lintegral_sq
        (measurable_edist_left (x := y)).aemeasurable
    simpa only [metricVariance, edist_comm] using hb
  have hpoint (x y : X) : edist x y ≤ (A x + W) + B y := by
    have h1 := ProbabilityMeasure.wassersteinOne_triangle
      (Measure.dirac x).toProbabilityMeasure μ (Measure.dirac y).toProbabilityMeasure
    have h2 := ProbabilityMeasure.wassersteinOne_triangle μ ν
      (Measure.dirac y).toProbabilityMeasure
    rw [ProbabilityMeasure.wassersteinOne_dirac_dirac,
      ProbabilityMeasure.wassersteinOne_dirac] at h1
    rw [ProbabilityMeasure.wassersteinOne_comm ν,
      ProbabilityMeasure.wassersteinOne_dirac] at h2
    have hb : (∫⁻ z, edist y z ∂(ν : Measure X)) = B y := by
      simp only [B, edist_comm]
    rw [hb] at h2
    calc
      _ ≤ A x + ProbabilityMeasure.wassersteinOne μ (Measure.dirac y).toProbabilityMeasure := h1
      _ ≤ A x + (W + B y) := add_le_add le_rfl h2
      _ = _ := (add_assoc _ _ _).symm
  have hc : (∫⁻ _ : X × X, W ^ 2 ∂ρ) ^ (1 / 2 : ℝ) = W := by
    simp only [lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [metricVariance_eq_lintegral_prod]
  calc
    _ ≤ (∫⁻ p : X × X, ((A p.1 + W) + B p.2) ^ 2 ∂ρ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun p => pow_le_pow_left' (hpoint p.1 p.2) 2)
        (by norm_num)
    _ ≤ (∫⁻ p : X × X, (A p.1 + W) ^ 2 ∂ρ) ^ (1 / 2 : ℝ) +
        (∫⁻ p : X × X, B p.2 ^ 2 ∂ρ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_half_lintegral_sq_add_le
        ((hA.comp measurable_fst).add_const W).aemeasurable
        (hB.comp measurable_snd).aemeasurable
    _ ≤ ((∫⁻ p : X × X, A p.1 ^ 2 ∂ρ) ^ (1 / 2 : ℝ) + W) +
        (∫⁻ p : X × X, B p.2 ^ 2 ∂ρ) ^ (1 / 2 : ℝ) := by
      refine add_le_add ?_ le_rfl
      have h := ENNReal.rpow_half_lintegral_sq_add_le
        (μ := ρ) (hA.comp measurable_fst).aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : X × X => W) ρ)
      simpa only [hc, Function.comp_def] using h
    _ ≤ (metricVariance (μ : Measure X) (μ : Measure X) ^ (1 / 2 : ℝ) + W) +
        metricVariance (ν : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) :=
      add_le_add (add_le_add (ENNReal.rpow_le_rpow hA2 (by norm_num)) le_rfl)
        (ENNReal.rpow_le_rpow hB2 (by norm_num))
    _ = _ := by rw [add_comm _ W]

section Bounded
variable [BoundedSpace X]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- On a bounded metric space the actual variance is bounded by squared diameter. -/
theorem metricVariance_le_diam_sq (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ≤
      ENNReal.ofReal (Metric.diam (univ : Set X)) ^ 2 := by
  unfold metricVariance
  calc
    _ ≤ ∫⁻ _ : X, ∫⁻ _ : X, ENNReal.ofReal (Metric.diam (univ : Set X)) ^ 2
        ∂(ν : Measure X) ∂(μ : Measure X) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      apply pow_le_pow_left'
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem
        (Bornology.isBounded_univ.mpr inferInstance) (mem_univ x) (mem_univ y))
    _ = _ := by simp

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Actual metric variance is finite on bounded spaces. -/
theorem metricVariance_ne_top (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (metricVariance_le_diam_sq μ ν)

/-- Squared distance is genuinely integrable under the independent probability product. -/
theorem integrable_sq_dist_prod (μ ν : ProbabilityMeasure X) :
    Integrable (fun p : X × X => dist p.1 p.2 ^ 2) ((μ : Measure X).prod (ν : Measure X)) := by
  apply Integrable.mono' (integrable_const (Metric.diam (univ : Set X) ^ 2))
    ((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable
  filter_upwards with p
  change ‖dist p.1 p.2 ^ 2‖ ≤ Metric.diam (univ : Set X) ^ 2
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (dist p.1 p.2))]
  exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem
    (Bornology.isBounded_univ.mpr inferInstance) (mem_univ p.1) (mem_univ p.2)) 2

/-- Finite metric variance equals the ordinary squared-distance product integral. -/
theorem metricVariance_eq_ofReal_integral_prod_sq (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) =
      ENNReal.ofReal (∫ p : X × X, dist p.1 p.2 ^ 2
        ∂(μ : Measure X).prod (ν : Measure X)) := by
  rw [metricVariance_eq_lintegral_prod,
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_dist_prod μ ν)
      (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [edist_dist, ENNReal.ofReal_pow dist_nonneg]

/-- The ordinary double integral agrees with the canonical finite metric variance. -/
theorem metricVariance_toReal_eq_integral_integral_sq (μ ν : ProbabilityMeasure X) :
    (metricVariance (μ : Measure X) (ν : Measure X)).toReal =
      ∫ x, ∫ y, dist x y ^ 2 ∂(ν : Measure X) ∂(μ : Measure X) := by
  rw [metricVariance_eq_ofReal_integral_prod_sq,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  exact integral_prod _ (integrable_sq_dist_prod μ ν)

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem root_variance_ne_top (μ ν : ProbabilityMeasure X) :
    metricVariance (μ : Measure X) (ν : Measure X) ^ (1 / 2 : ℝ) ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (metricVariance_ne_top μ ν)

/-- Ordinary real root-variance triangle inequality on bounded spaces. -/
theorem sqrt_metricVariance_triangle (μ ξ ν : ProbabilityMeasure X) :
    Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal ≤
      Real.sqrt (metricVariance (μ : Measure X) (ξ : Measure X)).toReal +
        Real.sqrt (metricVariance (ξ : Measure X) (ν : Measure X)).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨root_variance_ne_top μ ξ, root_variance_ne_top ξ ν⟩)
    (rpow_half_metricVariance_triangle μ ξ ν)
  simpa only [ENNReal.toReal_add (root_variance_ne_top μ ξ) (root_variance_ne_top ξ ν),
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using h

/-- The ordinary real dual distance is at most root variance on bounded spaces. -/
theorem ProbabilityMeasure.wassersteinOne_toReal_le_sqrt_metricVariance
    (μ ν : ProbabilityMeasure X) :
    (ProbabilityMeasure.wassersteinOne μ ν).toReal ≤
      Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal := by
  simpa only [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using
    ENNReal.toReal_mono (root_variance_ne_top μ ν)
      (ProbabilityMeasure.wassersteinOne_le_rpow_half_metricVariance μ ν)

/-- The ordinary real converse comparison on bounded spaces. -/
theorem sqrt_metricVariance_le_wassersteinOne_toReal_add (μ ν : ProbabilityMeasure X) :
    Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal ≤
      (ProbabilityMeasure.wassersteinOne μ ν).toReal +
        Real.sqrt (metricVariance (μ : Measure X) (μ : Measure X)).toReal +
        Real.sqrt (metricVariance (ν : Measure X) (ν : Measure X)).toReal := by
  have hw := ProbabilityMeasure.wassersteinOne_ne_top μ ν
  have ha := root_variance_ne_top μ μ
  have hb := root_variance_ne_top ν ν
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hw, ha⟩, hb⟩)
    (rpow_half_metricVariance_le_wassersteinOne_add μ ν)
  simpa only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hw, ha⟩) hb,
    ENNReal.toReal_add hw ha, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using h

end Bounded
end MeasureTheory
