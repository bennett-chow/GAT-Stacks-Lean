/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Integral
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Optimal transport maps calibrated by a Lipschitz function

A nonnegative integrable 1-Lipschitz function whose decrease equals the
pointwise transport distance certifies the optimality of the graph coupling.
Only weak transport duality is needed.
-/

set_option autoImplicit false
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- A Lipschitz calibration certifies optimality of the coupling obtained by
applying two measurable maps to the same random input. -/
theorem wassersteinOnePrimal_map_eq_of_calibration
    {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure Ω) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {φ : X → ℝ} (hφ : LipschitzWith 1 φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hfinite : (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂(μ : Measure Ω)) ≠ ⊤)
    (hcal : ∀ x, φ (f x) = dist (f x) (g x) + φ (g x)) :
    wassersteinOnePrimal (μ.map f) (μ.map g) =
      ∫⁻ x, edist (f x) (g x) ∂(μ : Measure Ω) := by
  have hupper : wassersteinOnePrimal (μ.map f) (μ.map g) ≤
      ∫⁻ x, edist (f x) (g x) ∂(μ : Measure Ω) := by
    have hq : ((μ : Measure Ω).map (fun x => (f x, g x))).IsCoupling
        (μ.map f : Measure X) (μ.map g : Measure X) :=
      ⟨Measure.fst_map_prodMk hf hg, Measure.snd_map_prodMk hf hg⟩
    exact (wassersteinOnePrimal_le_cost _ _ hq).trans_eq
      (lintegral_map measurable_edist (hf.prodMk hg))
  apply le_antisymm hupper
  have hφm : Measurable (fun x => ENNReal.ofReal (φ x)) :=
    hφ.continuous.measurable.ennreal_ofReal
  have hsmall : (∫⁻ x, ENNReal.ofReal (φ (g x)) ∂(μ : Measure Ω)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hfinite
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    rw [hcal x]
    exact le_add_of_nonneg_left dist_nonneg
  have he : (∫⁻ x, ENNReal.ofReal (φ (f x)) ∂(μ : Measure Ω)) =
      (∫⁻ x, edist (f x) (g x) ∂(μ : Measure Ω)) +
        ∫⁻ x, ENNReal.ofReal (φ (g x)) ∂(μ : Measure Ω) := by
    calc
      _ = ∫⁻ x, edist (f x) (g x) + ENNReal.ofReal (φ (g x))
          ∂(μ : Measure Ω) := by
        apply lintegral_congr
        intro x
        rw [hcal x, ENNReal.ofReal_add dist_nonneg (hφ0 (g x)), edist_dist]
      _ = _ := lintegral_add_left (hf.edist hg) _
  have hbound := lintegral_ofReal_le_lipschitz_mul_wassersteinOne_add
    (μ.map f) (μ.map g) hφ hφ0
  simp only [toMeasure_map, lintegral_map hφm hf, lintegral_map hφm hg,
    ENNReal.coe_one, one_mul, he] at hbound
  exact (ENNReal.le_of_add_le_add_right hsmall hbound).trans
    (wassersteinOne_le_wassersteinOnePrimal (μ.map f) (μ.map g))

/-- A distance-calibrated measurable map attains the primal transport cost.
The finite integral permits cancellation in the extended nonnegative reals. -/
theorem wassersteinOnePrimal_map_self_eq_of_calibration
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) {f : X → X}
    (hf : Measurable f) {φ : X → ℝ} (hφ : LipschitzWith 1 φ)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hfinite : (∫⁻ x, ENNReal.ofReal (φ x) ∂(μ : Measure X)) ≠ ⊤)
    (hcal : ∀ x, φ x = dist x (f x) + φ (f x)) :
    wassersteinOnePrimal μ (μ.map f) =
      ∫⁻ x, edist x (f x) ∂(μ : Measure X) := by
  simpa only [map_id, id_eq] using
    wassersteinOnePrimal_map_eq_of_calibration μ measurable_id hf hφ hφ0 hfinite hcal

/-- Contraction toward one center is optimal for every probability with finite
first moment. This includes the constant map and the identity map. -/
theorem wassersteinOnePrimal_map_homothety
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : ProbabilityMeasure E) (c : E) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hfinite : (∫⁻ x, edist x c ∂(μ : Measure E)) ≠ ⊤) :
    wassersteinOnePrimal μ (μ.map (AffineMap.homothety c a)) =
      ENNReal.ofReal (1 - a) * ∫⁻ x, edist x c ∂(μ : Measure E) := by
  have hf : Measurable (AffineMap.homothety c a) := by
    apply Continuous.measurable
    change Continuous (fun x : E => a • (x - c) + c)
    fun_prop
  have hdist (x : E) : dist x (AffineMap.homothety c a x) = (1 - a) * dist x c := by
    simp only [dist_eq_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    calc
      _ = ‖(1 - a) • (x - c)‖ := by
        congr 1
        rw [sub_smul, one_smul]
        abel
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha1)]
  have hcenter (x : E) : dist (AffineMap.homothety c a x) c = a * dist x c := by
    simp only [dist_eq_norm, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add,
      add_sub_cancel_right, norm_smul, Real.norm_of_nonneg ha0]
  rw [wassersteinOnePrimal_map_self_eq_of_calibration μ hf (LipschitzWith.dist_left c)
    (fun _ => dist_nonneg) (by simpa only [edist_dist] using hfinite)
    (fun x => by rw [hdist, hcenter]; ring)]
  simp_rw [edist_dist, hdist, ENNReal.ofReal_mul (sub_nonneg.mpr ha1)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end MeasureTheory.ProbabilityMeasure
