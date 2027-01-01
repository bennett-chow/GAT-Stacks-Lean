/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.TwoLevelDensity
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Small pairwise divergences with different reference-entropy limits

ER-MODEL-reference-entropy, EntropyRevision iteration136,
`prop:reference-entropy-guard`. The fixed background is Lebesgue probability on
[0,1]. Index n corresponds to the source integer j=n+2. The actual positive
densities have vanishing TV and both extended KL divergences, but bounded
reference entropies with limits zero and one. Uniform integrability fails.
This is a statistical model and asserts no geometric heat-kernel structure.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory InformationTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory.ReferenceEntropyCounterexample
open TwoLevel

/-- Lebesgue probability on the fixed unit interval, represented by restriction on the real line. -/
def background : Measure ℝ := volume.restrict (Icc 0 1)
instance instIsProbabilityMeasureBackground : IsProbabilityMeasure background := by
  constructor
  simp [background, Real.volume_Icc]

/-- Shifted integer index so every member satisfies j>=2. -/
def scale (n : ℕ) : ℝ := n + 2
/-- Exponentially shrinking background cell mass. -/
def cellMass (n : ℕ) : ℝ := Real.exp ( - scale n)
/-- The actual shrinking interval. -/
def cellSet (n : ℕ) : Set ℝ := Icc 0 (cellMass n)
/-- Smaller assigned cell mass. -/
def smallMass (n : ℕ) : ℝ := (scale n)⁻¹ ^ 2
/-- Larger assigned cell mass. -/
def largeMass (n : ℕ) : ℝ := (scale n)⁻¹
/-- The first actual positive density. -/
def rho (n : ℕ) : ℝ → ℝ := density (cellSet n) (cellMass n) (smallMass n)
/-- The second actual positive density. -/
def sigma (n : ℕ) : ℝ → ℝ := density (cellSet n) (cellMass n) (largeMass n)
/-- First actual tilted probability. -/
def mu (n : ℕ) : Measure ℝ := law background (cellSet n) (cellMass n) (smallMass n)
/-- Second actual tilted probability. -/
def nu (n : ℕ) : Measure ℝ := law background (cellSet n) (cellMass n) (largeMass n)

/-- Every shifted index lies in the source range j>=2. -/
theorem scale_ge_two (n : ℕ) : 2 ≤ scale n := by
  unfold scale
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The actual background cell mass is strictly between zero and one. -/
theorem cellMass_mem (n : ℕ) : cellMass n ∈ Ioo 0 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  linarith [scale_ge_two n]

/-- The larger assigned cell mass is strictly between zero and one. -/
theorem largeMass_mem (n : ℕ) : largeMass n ∈ Ioo 0 1 := by
  have h : 0 < scale n := by linarith [scale_ge_two n]
  exact ⟨inv_pos.mpr h, (inv_lt_one₀ h).mpr (by linarith [scale_ge_two n])⟩

/-- The smaller assigned cell mass is strictly between zero and one. -/
theorem smallMass_mem (n : ℕ) : smallMass n ∈ Ioo 0 1 := by
  have h := largeMass_mem n
  change 0 < (largeMass n) ^ 2 ∧ (largeMass n) ^ 2 < 1
  constructor
  · exact pow_pos h.1 2
  · nlinarith [h.1, h.2]

/-- The two assigned masses are ordered as in the source construction. -/
theorem smallMass_le_largeMass (n : ℕ) : smallMass n ≤ largeMass n := by
  have h := largeMass_mem n
  change (largeMass n) ^ 2 ≤ largeMass n
  nlinarith [h.1, h.2]

/-- The actual closed interval is measurable. -/
theorem measurable_cellSet (n : ℕ) : MeasurableSet (cellSet n) := measurableSet_Icc

/-- The shrinking interval has exactly the prescribed Lebesgue mass. -/
theorem background_cellSet (n : ℕ) : background (cellSet n) = ENNReal.ofReal (cellMass n) := by
  rw [background, Measure.restrict_apply (measurable_cellSet n)]
  have hs : cellSet n ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (cellMass_mem n).2.le
  rw [inter_eq_left.mpr hs]
  simp only [cellSet, Real.volume_Icc, sub_zero]

/-- The real background mass equals the positive exponential parameter. -/
theorem background_real_cellSet (n : ℕ) : background.real (cellSet n) = cellMass n := by
  rw [measureReal_def, background_cellSet, ENNReal.toReal_ofReal (cellMass_mem n).1.le]

instance instIsProbabilityMeasureMu (n : ℕ) : IsProbabilityMeasure (mu n) :=
  isProbabilityMeasure_law (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n) (smallMass_mem n)

instance instIsProbabilityMeasureNu (n : ℕ) : IsProbabilityMeasure (nu n) :=
  isProbabilityMeasure_law (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n) (largeMass_mem n)

/-- The first density is strictly positive at every point. -/
theorem rho_pos (n : ℕ) (x : ℝ) : 0 < rho n x :=
  density_pos (cellMass_mem n) (smallMass_mem n) x

/-- The second density is strictly positive at every point. -/
theorem sigma_pos (n : ℕ) (x : ℝ) : 0 < sigma n x :=
  density_pos (cellMass_mem n) (largeMass_mem n) x

/-- The first actual density is normalized. -/
theorem integral_rho (n : ℕ) : (∫ x, rho n x ∂background) = 1 :=
  integral_density (measurable_cellSet n) (background_real_cellSet n) (cellMass_mem n) _

/-- The second actual density is normalized. -/
theorem integral_sigma (n : ℕ) : (∫ x, sigma n x ∂background) = 1 :=
  integral_density (measurable_cellSet n) (background_real_cellSet n) (cellMass_mem n) _

/-- The actual one-half L1 distance is the difference of assigned cell masses. -/
theorem total_variation_eq (n : ℕ) :
    (1 / 2 : ℝ) * (∫ x, |rho n x - sigma n x| ∂background) = largeMass n - smallMass n := by
  rw [rho, sigma, half_integral_abs_density_sub (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n)]
  rw [abs_of_nonpos (sub_nonpos.mpr (smallMass_le_largeMass n))]
  ring

/-- The actual forward extended KL is controlled by log(j)/j. -/
theorem kl_forward_bound (n : ℕ) : klDiv (nu n) (mu n) ≤
    ENNReal.ofReal (Real.log (scale n) / (scale n)) := by
  have h := klDiv_law_le_forward (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n) (smallMass_mem n) (largeMass_mem n) (smallMass_le_largeMass n)
  have hn : scale n ≠ 0 := by linarith [scale_ge_two n]
  have he : largeMass n / smallMass n = scale n := by
    unfold largeMass smallMass
    field_simp
  rw [he] at h
  simpa only [Function.comp_def, Pi.div_def, nu, mu, largeMass, div_eq_mul_inv, mul_comm] using h

/-- The actual reverse extended KL has a vanishing rational upper bound. -/
theorem kl_reverse_bound (n : ℕ) : klDiv (mu n) (nu n) ≤
    ENNReal.ofReal ((largeMass n - smallMass n) / (1 - largeMass n)) :=
  klDiv_law_le_reverse (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n) (smallMass_mem n) (largeMass_mem n) (smallMass_le_largeMass n)

/-- The exact entropy formula separates the concentration scale from the vanishing terms. -/
theorem entropy_formula (n : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (∫ x, density (cellSet n) (cellMass n) p x *
      Real.log (density (cellSet n) (cellMass n) p x) ∂background) =
      p * scale n + p * Real.log p + (1 - p) * Real.log (1 - p) -
      (1 - p) * Real.log (1 - cellMass n) := by
  rw [integral_density_log_density (measurable_cellSet n) (background_real_cellSet n)
    (cellMass_mem n), Real.log_div (ne_of_gt hp.1) (ne_of_gt (cellMass_mem n).1),
    Real.log_div (ne_of_gt (sub_pos.mpr hp.2)) (ne_of_gt (sub_pos.mpr (cellMass_mem n).2)),
    cellMass, Real.log_exp]
  ring

/-- Exact first reference entropy, with leading term 1/j. -/
theorem rho_entropy_formula (n : ℕ) :
    (∫ x, rho n x * Real.log (rho n x) ∂background) =
      largeMass n + smallMass n * Real.log (smallMass n) +
      (1 - smallMass n) * Real.log (1 - smallMass n) -
      (1 - smallMass n) * Real.log (1 - cellMass n) := by
  rw [rho, entropy_formula n (smallMass_mem n)]
  have hn : scale n ≠ 0 := by linarith [scale_ge_two n]
  have he : smallMass n * scale n = largeMass n := by
    unfold smallMass largeMass
    field_simp
  rw [he]

/-- Exact second reference entropy, with leading term one. -/
theorem sigma_entropy_formula (n : ℕ) :
    (∫ x, sigma n x * Real.log (sigma n x) ∂background) =
      1 + largeMass n * Real.log (largeMass n) +
      (1 - largeMass n) * Real.log (1 - largeMass n) -
      (1 - largeMass n) * Real.log (1 - cellMass n) := by
  rw [sigma, entropy_formula n (largeMass_mem n)]
  have hn : scale n ≠ 0 := by linarith [scale_ge_two n]
  have he : largeMass n * scale n = 1 := by unfold largeMass; field_simp
  rw [he]

/-- The second entropy retains order-one mass on the shrinking cell. -/
theorem sigma_entropy_cell (n : ℕ) :
    (∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background) =
      1 - Real.log (scale n) / scale n := by
  have he : (∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background) =
      cellMass n * (largeMass n / cellMass n * Real.log (largeMass n / cellMass n)) := by
    calc
      _ = ∫ _ in cellSet n, largeMass n / cellMass n *
          Real.log (largeMass n / cellMass n) ∂background := by
        apply setIntegral_congr_fun (measurable_cellSet n)
        intro x hx
        simp only [sigma, density, cell, ite_eq_left hx]
      _ = _ := by rw [setIntegral_const, smul_eq_mul, background_real_cellSet]
  rw [he, Real.log_div (ne_of_gt (largeMass_mem n).1) (ne_of_gt (cellMass_mem n).1)]
  have ha : cellMass n ≠ 0 := ne_of_gt (cellMass_mem n).1
  have hn : scale n ≠ 0 := by linarith [scale_ge_two n]
  rw [cellMass, Real.log_exp, largeMass, Real.log_inv]
  field_simp
  ring

/-- The shifted scale still tends to infinity. -/
theorem tendsto_scale : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop
  dsimp [scale]
  linarith

/-- Both assigned cell masses vanish. -/
theorem tendsto_largeMass : Tendsto largeMass atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_scale

/-- The smaller assigned mass tends to zero. -/
theorem tendsto_smallMass : Tendsto smallMass atTop (𝓝 0) := by
  change Tendsto (fun n => (largeMass n) ^ 2) atTop (𝓝 0)
  simpa only [Function.comp_def, Pi.div_def, smallMass, largeMass,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    using tendsto_largeMass.pow 2

/-- The actual background cell mass vanishes exponentially. -/
theorem tendsto_cellMass : Tendsto cellMass atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_scale

/-- The logarithmic ratio controlling both KL and the concentrated entropy vanishes. -/
theorem tendsto_log_div_scale :
    Tendsto (fun n => Real.log (scale n) / scale n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Pi.div_def, pow_one, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_scale

/-- Actual total variation tends to zero under the stated one-half convention. -/
theorem tendsto_total_variation :
    Tendsto (fun n => (1 / 2 : ℝ) * (∫ x, |rho n x - sigma n x| ∂background)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Pi.div_def, total_variation_eq, sub_zero] using
    tendsto_largeMass.sub tendsto_smallMass

/-- The actual extended KL divergence vanishes in the first direction. -/
theorem tendsto_kl_forward : Tendsto (fun n => klDiv (nu n) (mu n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ENNReal.ofReal (Real.log (scale n) / scale n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_log_div_scale
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) kl_forward_bound

/-- The actual extended KL divergence vanishes in the reverse direction. -/
theorem tendsto_kl_reverse : Tendsto (fun n => klDiv (mu n) (nu n)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => (largeMass n - smallMass n) / (1 - largeMass n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_def, sub_zero, zero_div] using
      (tendsto_largeMass.sub tendsto_smallMass).div
        (tendsto_const_nhds.sub tendsto_largeMass) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have h : Tendsto (fun n => ENNReal.ofReal ((largeMass n - smallMass n) / (1 - largeMass n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) kl_reverse_bound

/-- Vanishing logarithmic remainder for any vanishing mass sequence. -/
theorem tendsto_entropy_remainder {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => h n * Real.log (h n) + (1 - h n) * Real.log (1 - h n) -
      (1 - h n) * Real.log (1 - cellMass n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 - h n) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Pi.div_def, sub_zero] using tendsto_const_nhds.sub hh
  have ha : Tendsto (fun n => 1 - cellMass n) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Pi.div_def, sub_zero] using
      tendsto_const_nhds.sub tendsto_cellMass
  have hl : Tendsto (fun n => Real.log (1 - cellMass n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp ha
  have hx := (Real.continuous_mul_log.tendsto 0).comp hh
  have hy := (Real.continuous_mul_log.tendsto 1).comp h1
  simpa only [Function.comp_def, Pi.div_def, zero_mul, Real.log_one, mul_zero,
    add_zero, sub_zero] using
    (hx.add hy).sub (h1.mul hl)

/-- First actual reference entropy tends to zero. -/
theorem tendsto_rho_entropy :
    Tendsto (fun n => ∫ x, rho n x * Real.log (rho n x) ∂background) atTop (𝓝 0) := by
  have h := tendsto_largeMass.add (tendsto_entropy_remainder tendsto_smallMass)
  convert h using 1
  · funext n
    rw [rho_entropy_formula]
    ring
  · norm_num

/-- Second actual reference entropy tends to one, although both pairwise KL distances vanish. -/
theorem tendsto_sigma_entropy :
    Tendsto (fun n => ∫ x, sigma n x * Real.log (sigma n x) ∂background) atTop (𝓝 1) := by
  have h' : Tendsto (fun n => 1 + (largeMass n * Real.log (largeMass n) +
      (1 - largeMass n) * Real.log (1 - largeMass n) -
      (1 - largeMass n) * Real.log (1 - cellMass n)))
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add (tendsto_entropy_remainder tendsto_largeMass)
  convert h' using 1
  · funext n
    rw [sigma_entropy_formula]
    ring
  · norm_num

/-- Both complete entropy sequences are bounded, not just eventually bounded. -/
theorem bounded_reference_entropies :
    Bornology.IsBounded (range (fun n => ∫ x, rho n x * Real.log (rho n x) ∂background)) ∧
    Bornology.IsBounded (range (fun n => ∫ x, sigma n x * Real.log (sigma n x) ∂background)) :=
  ⟨tendsto_rho_entropy.cauchySeq.isBounded_range, tendsto_sigma_entropy.cauchySeq.isBounded_range⟩

/-- Order-one entropy stays on cells whose background measure vanishes. -/
theorem tendsto_sigma_entropy_cell :
    Tendsto (fun n => ∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background)
      atTop (𝓝 1) := by
  simpa only [Function.comp_def, Pi.div_def, sigma_entropy_cell, sub_zero] using
    tendsto_const_nhds.sub tendsto_log_div_scale

/-- The actual entropy observables are integrable for every index. -/
theorem integrable_rho_entropy (n : ℕ) :
    Integrable (fun x => rho n x * Real.log (rho n x)) background :=
  integrable_comp_density (measurable_cellSet n) _ _ (fun z => z * Real.log z)

/-- The second reference-entropy observable is integrable at every index. -/
theorem integrable_sigma_entropy (n : ℕ) :
    Integrable (fun x => sigma n x * Real.log (sigma n x)) background :=
  integrable_comp_density (measurable_cellSet n) _ _ (fun z => z * Real.log z)

/-- Uniform absolute continuity of the entropy integrals fails on the actual shrinking cells. -/
theorem not_unifIntegrable_sigma_entropy :
    ¬ UnifIntegrable (fun n x => sigma n x * Real.log (sigma n x)) 1 background := by
  intro hu
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.mp hu (1 / 4 : ℝ≥0∞) (by norm_num)
  have hm : Tendsto (fun n => background (cellSet n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, background_cellSet, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_cellMass
  have hme : ∀ᶠ n in atTop, background (cellSet n) ≤ δ :=
    (hm.eventually (gt_mem_nhds hδ)).mono (fun _ h => h.le)
  have hie : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < ∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background :=
    tendsto_sigma_entropy_cell.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ)<1))
  obtain ⟨n, hn, hI⟩ := (hme.and hie).exists
  have hi := (integrable_sigma_entropy n).aestronglyMeasurable.restrict (s := cellSet n)
  have hnorm : ‖∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background‖ₑ ≤
      eLpNorm (fun x => sigma n x * Real.log (sigma n x)) 1 (background.restrict (cellSet n)) := by
    rw [eLpNorm_one_eq_lintegral_enorm hi]
    exact enorm_integral_le_lintegral_enorm _
  have hbad : ENNReal.ofReal (1 / 2 : ℝ) ≤ (1 / 4 : ℝ≥0∞) := calc
    _ ≤ ENNReal.ofReal (∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background) :=
      ENNReal.ofReal_le_ofReal hI.le
    _ ≤ ‖∫ x in cellSet n, sigma n x * Real.log (sigma n x) ∂background‖ₑ :=
      Real.ofReal_le_enorm _
    _ ≤ _ := hnorm.trans (hbound n (cellSet n) hn)
  have hreal := ENNReal.toReal_mono (by finiteness) hbad
  norm_num at hreal

/-- Consequently the canonical probabilistic L1 uniform-integrability predicate also fails. -/
theorem not_uniformIntegrable_sigma_entropy :
    ¬ UniformIntegrable (fun n x => sigma n x * Real.log (sigma n x)) 1 background :=
  fun h => not_unifIntegrable_sigma_entropy h.1

/-- Complete actual statistical model: pairwise TV and extended KL vanish, while the
bounded reference entropies have different limits and uniform integrability fails. -/
theorem reference_entropy_counterexample :
    (∀ n, (∀ x, 0 < rho n x ∧ 0 < sigma n x) ∧
      Measurable (rho n) ∧ Measurable (sigma n) ∧
      (∫ x, rho n x ∂background) = 1 ∧ (∫ x, sigma n x ∂background) = 1 ∧
      IsProbabilityMeasure (mu n) ∧ IsProbabilityMeasure (nu n)) ∧
    Tendsto (fun n => (1 / 2 : ℝ) * (∫ x, |rho n x - sigma n x| ∂background)) atTop (𝓝 0) ∧
    Tendsto (fun n => klDiv (nu n) (mu n)) atTop (𝓝 0) ∧
    Tendsto (fun n => klDiv (mu n) (nu n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, rho n x * Real.log (rho n x) ∂background) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, sigma n x * Real.log (sigma n x) ∂background) atTop (𝓝 1) ∧
    Bornology.IsBounded (range (fun n => ∫ x, rho n x * Real.log (rho n x) ∂background)) ∧
    Bornology.IsBounded (range (fun n => ∫ x, sigma n x * Real.log (sigma n x) ∂background)) ∧
    ¬ UniformIntegrable (fun n x => sigma n x * Real.log (sigma n x)) 1 background := by
  refine ⟨?_, tendsto_total_variation, tendsto_kl_forward, tendsto_kl_reverse,
    tendsto_rho_entropy, tendsto_sigma_entropy, bounded_reference_entropies.1,
    bounded_reference_entropies.2, not_uniformIntegrable_sigma_entropy⟩
  intro n
  exact ⟨fun x => ⟨rho_pos n x, sigma_pos n x⟩,
    measurable_density (measurable_cellSet n) _ _, measurable_density (measurable_cellSet n) _ _,
    integral_rho n, integral_sigma n, inferInstance, inferInstance⟩

/-- Neither actual pairwise divergence is infinite, at any index. -/
theorem kl_finite (n : ℕ) : klDiv (mu n) (nu n) ≠ ∞ ∧ klDiv (nu n) (mu n) ≠ ∞ := by
  constructor
  · rw [mu, nu, klDiv_law (measurable_cellSet n) (background_real_cellSet n)
      (cellMass_mem n) (smallMass_mem n) (largeMass_mem n)]
    exact ENNReal.ofReal_ne_top
  · rw [mu, nu, klDiv_law (measurable_cellSet n) (background_real_cellSet n)
      (cellMass_mem n) (largeMass_mem n) (smallMass_mem n)]
    exact ENNReal.ofReal_ne_top

end MeasureTheory.ReferenceEntropyCounterexample
