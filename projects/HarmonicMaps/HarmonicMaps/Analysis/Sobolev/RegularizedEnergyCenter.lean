/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized energy as a function of its center

For each fixed radius, the positive-part energy is continuous in its center and
uniformly bounded by the total weak energy times the scale factor. It is therefore
integrable against every finite measure, including singular measures unrelated to
volume. This supplies the measure-side input to the L² approximation theorem.
-/

open MeasureTheory Set Filter
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
private theorem regularizedProfile_norm_le_one (a x : E) (r : ℝ) :
    ‖max (1 - 2 * (‖x - a‖ ^ 2 / (2 * r ^ 2))) 0‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  apply max_le _ (by norm_num)
  have hh : 0 ≤ ‖x - a‖ ^ 2 / (2 * r ^ 2) := by positivity
  linarith

/-- At every fixed radius, regularized energy is continuous in its center. -/
theorem continuous_regularizedDirichletEnergy_center
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (r : ℝ) :
    Continuous (fun a => regularizedDirichletEnergy hu a r) := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy
  apply continuous_const.mul
  refine continuous_of_dominated
    (fun a => (integrable_weakEnergyDensity hu).aestronglyMeasurable.mul
      (by fun_prop)) ?_ (integrable_weakEnergyDensity hu).norm ?_
  · intro a
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (regularizedProfile_norm_le_one a x r)
  · exact Eventually.of_forall fun x => by fun_prop

/-- Uniform control by the total energy, with the absolute scale factor. -/
theorem norm_regularizedDirichletEnergy_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (a : E) (r : ℝ) :
    ‖regularizedDirichletEnergy hu a r‖ ≤
      ‖r ^ (2 - (d : ℝ))‖ * ∫ x in Ω, weakEnergyDensity hu x := by
  unfold regularizedDirichletEnergy weightedDirichletEnergy
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (integrable_weakEnergyDensity hu)
  exact Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_of_nonneg (weakEnergyDensity_nonneg hu x)]
    exact mul_le_of_le_one_right (weakEnergyDensity_nonneg hu x)
      (regularizedProfile_norm_le_one a x r)

/-- Regularized energy can be integrated over centers against any finite measure. -/
theorem integrable_regularizedDirichletEnergy_center
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (μ : Measure E) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun a => regularizedDirichletEnergy hu a r) μ :=
  Integrable.of_bound (continuous_regularizedDirichletEnergy_center hu r).aestronglyMeasurable
    _ (Eventually.of_forall fun a => norm_regularizedDirichletEnergy_le hu a r)
end DeGiorgi

end

/-!
# Joint center-radius measurability of actual regularized energy

Replace the fixed weak-energy density by its measurable
representative inside its original-source integral, using almost-everywhere
equality for each parameter. The result applies to arbitrary center measures
and measurable moving cutoffs; no relation to source volume is imposed.
-/

open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

theorem measurable_regularizedDirichletEnergy_center_radius
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      regularizedDirichletEnergy hu p.1 p.2) := by
  let ν := volume.restrict Ω
  have he := (integrable_weakEnergyDensity hu).aestronglyMeasurable
  let g := he.mk (weakEnergyDensity hu)
  have hg : StronglyMeasurable g := he.stronglyMeasurable_mk
  have hge : weakEnergyDensity hu =ᵐ[ν] g := he.ae_eq_mk
  let F := fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
    g p.2 * max (1 - 2 * (‖p.2 - p.1.1‖ ^ 2 / (2 * p.1.2 ^ 2))) 0
  have hF : StronglyMeasurable F := by
    apply (hg.comp_measurable measurable_snd).mul
    exact (by fun_prop : Measurable (fun p :
      (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
      max (1 - 2 * (‖p.2 - p.1.1‖ ^ 2 / (2 * p.1.2 ^ 2))) 0)).stronglyMeasurable
  have hI : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ∫ x, F (p, x) ∂ν) := hF.integral_prod_right'.measurable
  have hid (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      regularizedDirichletEnergy hu p.1 p.2 =
        p.2 ^ (2 - (d : ℝ)) * ∫ x, F (p, x) ∂ν := by
    unfold regularizedDirichletEnergy weightedDirichletEnergy
    congr 1
    apply integral_congr_ae
    filter_upwards [hge] with x hx
    dsimp only [F]
    rw [hx]
  simp_rw [hid]
  exact (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
    p.2 ^ (2 - (d : ℝ)))).mul hI

end DeGiorgi
end
