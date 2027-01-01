/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.Affine
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
/-!
# Affine change of variables on arbitrary measurable restrictions

The Bochner integral over the preimage of a set transforms by the usual Haar
Jacobian under translation and nonzero scalar dilation. The measure transport
is reused from the pinned DifferentialGeometry library; no integrability or
boundary-null hypothesis is added to the exact change-of-variables identity.
-/

open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Translation and nonzero dilation give the exact restricted integral formula. -/
theorem integral_comp_add_smul (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (b : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    (∫ x in (fun y => b + r • y) ⁻¹' s, f (b + r • x) ∂μ) =
      |(r ^ Module.finrank ℝ E)⁻¹| • ∫ x in s, f x ∂μ := by
  let e : E ≃ᵐ E :=
    (MeasurableEquiv.smul₀ r hr).trans (MeasurableEquiv.addLeft b)
  have hmap : (μ.restrict (e ⁻¹' s)).map e =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • μ.restrict s :=
    Measure.map_add_smul_restrict_addHaar μ b hr s
  change (∫ x in e ⁻¹' s, f (e x) ∂μ) = _
  rw [← integral_map_equiv e, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]
/-- Normalized averages are unchanged by affine scalar changes of variables. -/
theorem setAverage_comp_add_smul (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → F) (b : E) {r : ℝ} (hr : r ≠ 0) (s : Set E) :
    (⨍ x in (fun y => b + r • y) ⁻¹' s, f (b + r • x) ∂μ) = ⨍ x in s, f x ∂μ := by
  have hm : μ ((fun y => b + r • y) ⁻¹' s) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| * μ s := by
    have hh := congrArg (fun ν : Measure E => ν Set.univ)
      (Measure.map_add_smul_restrict_addHaar μ b hr s)
    simpa only [Measure.map_apply (show Measurable (fun x : E => b + r • x) by fun_prop)
      MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] using hh
  have hc : |(r ^ Module.finrank ℝ E)⁻¹| ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hr))
  rw [setAverage_eq, setAverage_eq, integral_comp_add_smul μ f b hr s,
    measureReal_def, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rfl

omit [NormedSpace ℝ F] in
/-- Exact Lᵖ scaling under a nonzero affine dilation, on the actual inverse-image domain. -/
theorem eLpNorm_comp_add_smul (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {f : E → F} {p : ℝ≥0∞} {s : Set E}
    (hf : AEStronglyMeasurable f (μ.restrict s)) (b : E) {r : ℝ} (hr : r ≠ 0) :
    eLpNorm (fun x => f (b + r • x)) p (μ.restrict ((fun x => b + r • x) ⁻¹' s)) =
      (ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|) ^ (1 / p).toReal *
        eLpNorm f p (μ.restrict s) := by
  have hmap : AEStronglyMeasurable f
      ((μ.restrict ((fun x => b + r • x) ⁻¹' s)).map (fun x => b + r • x)) := by
    rw [Measure.map_add_smul_restrict_addHaar μ b hr s]
    exact hf.smul_measure _
  change eLpNorm (f ∘ (fun x => b + r • x)) p
    (μ.restrict ((fun x => b + r • x) ⁻¹' s)) = _
  rw [← eLpNorm_map_measure hmap (show AEMeasurable (fun x : E => b + r • x)
    (μ.restrict ((fun x => b + r • x) ⁻¹' s)) from (by fun_prop)),
    Measure.map_add_smul_restrict_addHaar μ b hr s,
    eLpNorm_smul_measure_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr
      (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr))))) f p (μ.restrict s), smul_eq_mul]
end MeasureTheory

namespace Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact open-ball preimage under translation and positive scalar dilation. -/
theorem preimage_add_smul_ball (b a : E) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun y => b + r • y) ⁻¹' ball (b + r • a) (r * s) = ball a s := by
  ext y
  simp only [mem_preimage, mem_ball, dist_add_left, dist_smul₀,
    Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
end Metric

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace MeasureTheory

section Dilation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F]

/-- A scalar contraction preserves Lᵖ on the same origin-centered ball.
The scalar can be negative, and the exponent and ball radius are arbitrary. -/
theorem MemLp.comp_smul_ball {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → F} {p : ℝ≥0∞} {R a : ℝ}
    (hf : MemLp f p (μ.restrict (ball (0 : E) R)))
    (ha₁ : |a| ≤ 1) :
    MemLp (fun x => f (a • x)) p (μ.restrict (ball (0 : E) R)) := by
  by_cases ha : a = 0
  · subst a
    let : IsFiniteMeasure (μ.restrict (ball (0 : E) R)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := R))⟩
    simpa only [zero_smul] using (memLp_const (f 0) :
      MemLp (fun _ : E => f 0) p (μ.restrict (ball (0 : E) R)))
  have hpre : ball (0 : E) R ⊆
      (fun x : E => (0 : E) + a • x) ⁻¹' ball (0 : E) R := by
    intro x hx
    have hx' : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    simp only [mem_preimage, zero_add, mem_ball, dist_zero_right, norm_smul,
      Real.norm_eq_abs]
    calc
      |a| * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ha₁ (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < R := hx'
  have hm := (hf.comp_add_smul (0 : E) ha).mono_measure
    (Measure.restrict_mono_set μ hpre)
  simpa only [zero_add] using hm

end Dilation

end MeasureTheory
end

noncomputable section
open Set Metric
open scoped ENNReal
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The exact ball integral under dimensional rescaling, for arbitrary lower
integrals, including nonmeasurable nonnegative integrands. -/
theorem Measure.setLIntegral_rescale_ball (μ : Measure E) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (s : ℝ) (f : E → ℝ≥0∞) :
    (∫⁻ y in ball (0 : E) s, f y
      ∂((ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun y => t⁻¹ • y))) =
      (ENNReal.ofReal t)⁻¹ ^ k * ∫⁻ y in ball (0 : E) (t * s), f (t⁻¹ • y) ∂μ := by
  let e : E ≃ᵐ E := MeasurableEquiv.smul₀ (t⁻¹ : ℝ) (inv_ne_zero ht.ne')
  have he : MeasurableEmbedding (fun y : E => t⁻¹ • y) := e.measurableEmbedding
  have hball : (fun y : E => t⁻¹ • y) ⁻¹' ball (0 : E) s =
      ball (0 : E) (t * s) := by
    ext y
    simp only [mem_preimage, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    rw [inv_mul_lt_iff₀ ht]
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    he.restrict_map, he.lintegral_map, hball]


end MeasureTheory
end
