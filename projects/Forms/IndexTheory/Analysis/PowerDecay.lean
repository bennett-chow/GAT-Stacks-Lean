import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability of power decay on a Euclidean exterior

This is the radial measure-theory step used after geometric curvature and
volume-density bounds have been derived on an ALE chart.
-/

namespace MeasureTheory

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Radial integrability outside a closed ball is the corresponding weighted
one-dimensional integrability statement. -/
theorem integrableOn_compl_closedBall_fun_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x : E => f ‖x‖) (closedBall (0 : E) R)ᶜ μ ↔
      IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • f r) (Ioi R) := by
  calc
    _ ↔ Integrable (fun x : E => (Ioi R).indicator f ‖x‖) μ := by
      rw [← integrable_indicator_iff measurableSet_closedBall.compl]
      apply integrable_congr
      exact Filter.Eventually.of_forall fun x => by
        simp only [indicator, mem_compl_iff, mem_closedBall, dist_zero_right,
          not_le, mem_Ioi]
    _ ↔ IntegrableOn ((Ioi R).indicator
        (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • f r)) (Ioi 0) := by
      rw [integrable_fun_norm_addHaar μ]
      apply integrableOn_congr_fun _ measurableSet_Ioi
      intro r _
      by_cases hr : R < r <;> simp [indicator, hr]
    _ ↔ Integrable ((Ioi R).indicator
        (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • f r)) := by
      apply integrableOn_iff_integrable_of_support_subset
      intro r hr
      have hmem : r ∈ Ioi R := support_indicator_subset hr
      exact lt_of_le_of_lt hR hmem
    _ ↔ _ := by rw [integrable_indicator_iff measurableSet_Ioi]

/-- Radial integration on an exterior, with the actual Haar normalization. -/
theorem integral_compl_closedBall_fun_norm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (closedBall (0 : E) R)ᶜ, f ‖x‖ ∂μ) =
      (Module.finrank ℝ E) • μ.real (ball (0 : E) 1) •
        ∫ r in Ioi R, r ^ (Module.finrank ℝ E - 1) • f r := by
  calc
    _ = ∫ x : E, (Ioi R).indicator f ‖x‖ ∂μ := by
      rw [← integral_indicator measurableSet_closedBall.compl]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [indicator, mem_compl_iff, mem_closedBall, dist_zero_right,
          not_le, mem_Ioi]
    _ = (Module.finrank ℝ E) • μ.real (ball (0 : E) 1) •
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • (Ioi R).indicator f r :=
      integral_fun_norm_addHaar μ _
    _ = _ := by
      congr 1
      have heq : (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • (Ioi R).indicator f r) =
          (Ioi R).indicator (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • f r) := by
        funext r
        by_cases hr : R < r <;> simp [indicator, hr]
      have hsub : Ioi R ⊆ Ioi (0 : ℝ) := fun _ hr => lt_of_le_of_lt hR hr
      rw [heq, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]

/-- Any power strictly faster than the dimension is integrable on an exterior. -/
theorem integrableOn_compl_closedBall_rpow_norm {α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ (-α)) (closedBall (0 : E) R)ᶜ μ := by
  rw [integrableOn_compl_closedBall_fun_norm μ (f := fun r : ℝ => r ^ (-α)) hR.le]
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) - α < -1 := by
    rw [Nat.cast_sub hd]
    norm_num
    linarith
  apply (integrableOn_Ioi_rpow_of_lt he hR).congr_fun _ measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hR.trans hr
  simp only [smul_eq_mul]
  rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
  congr 1

/-- The exact tail of a radial power; the decay exponent is the excess over dimension. -/
theorem integral_rpow_norm_compl_closedBall {α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R) :
    (∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ (-α) ∂μ) =
      ((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) /
        (α - Module.finrank ℝ E)) * R ^ ((Module.finrank ℝ E : ℝ) - α) := by
  rw [integral_compl_closedBall_fun_norm μ (fun r : ℝ => r ^ (-α)) hR.le]
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have heq : (∫ r in Ioi R, r ^ (Module.finrank ℝ E - 1) • r ^ (-α)) =
      ∫ r in Ioi R, r ^ ((Module.finrank ℝ E : ℝ) - 1 - α) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add (hR.trans hr), Nat.cast_sub hd]
    simp only [Nat.cast_one, sub_eq_add_neg]
  rw [heq, integral_Ioi_rpow_of_lt (by linarith :
      (Module.finrank ℝ E : ℝ) - 1 - α < -1) hR]
  have he : (Module.finrank ℝ E : ℝ) - 1 - α + 1 =
      (Module.finrank ℝ E : ℝ) - α := by ring
  rw [he]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hden : (Module.finrank ℝ E : ℝ) - α = -(α - Module.finrank ℝ E) := by ring
  rw [hden, neg_div_neg_eq]
  ring

/-- A measurable function bounded by sufficiently fast radial power decay is
integrable on the actual exterior of a closed ball. -/
theorem integrableOn_compl_closedBall_of_norm_le_rpow
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {C α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R)
    (hf : AEStronglyMeasurable f (μ.restrict (closedBall (0 : E) R)ᶜ))
    (hbound : ∀ᵐ x ∂μ.restrict (closedBall (0 : E) R)ᶜ,
      ‖f x‖ ≤ C * ‖x‖ ^ (-α)) :
    IntegrableOn f (closedBall (0 : E) R)ᶜ μ := by
  exact ((integrableOn_compl_closedBall_rpow_norm μ hα hR).const_mul C).mono' hf hbound

/-- A power-decay bound gives the corresponding quantitative integral tail. -/
theorem integral_norm_compl_closedBall_le_of_norm_le_rpow
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {C α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R)
    (hf : AEStronglyMeasurable f (μ.restrict (closedBall (0 : E) R)ᶜ))
    (hbound : ∀ᵐ x ∂μ.restrict (closedBall (0 : E) R)ᶜ,
      ‖f x‖ ≤ C * ‖x‖ ^ (-α)) :
    (∫ x in (closedBall (0 : E) R)ᶜ, ‖f x‖ ∂μ) ≤
      C * (((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) /
        (α - Module.finrank ℝ E)) * R ^ ((Module.finrank ℝ E : ℝ) - α)) := by
  calc
    _ ≤ ∫ x in (closedBall (0 : E) R)ᶜ, C * ‖x‖ ^ (-α) ∂μ :=
      integral_mono_ae
        (integrableOn_compl_closedBall_of_norm_le_rpow μ hα hR hf hbound).norm
        ((integrableOn_compl_closedBall_rpow_norm μ hα hR).const_mul C) hbound
    _ = _ := by rw [integral_const_mul, integral_rpow_norm_compl_closedBall μ hα hR]

end MeasureTheory
