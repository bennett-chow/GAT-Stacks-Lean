/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness

/-! # Comparing the original and interior pole laws at centers with positive mass -/
noncomputable section
open Set Metric MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- With a finite transport budget and a positive lower mass bound, one enlarged
radius works on every row and at every center. This only uses the two actual laws
on the same metric slice. The transport budget need not tend to zero. -/
theorem exists_radius_retaining_mass_of_bounded_transport
    (r β : ℝ) (hr : 0 < r) (hβ : 0 < β) (D : ℝ≥0) :
    ∃ R : ℝ, 0 < R ∧ ∀ {X : Type u} [PseudoMetricSpace X] [SecondCountableTopology X]
      [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : ProbabilityMeasure X) (z : X),
      wassersteinOnePrimal μ ν ≤ (D : ℝ≥0∞) →
        β ≤ μ.toMeasure.real (ball z r) → β / 2 ≤ ν.toMeasure.real (ball z R) := by
  let A := max r (2 * (D : ℝ) / β)
  have pos : 0 < A := hr.trans_le (le_max_left _ _)
  have cost : (D : ℝ) / A ≤ β / 2 := by
    have large := (div_le_iff₀ hβ).mp (le_max_right r (2 * (D : ℝ) / β))
    apply (div_le_iff₀ pos).mpr
    dsimp only [A] at *
    linarith
  refine ⟨2*A, by positivity, ?_⟩
  intro X _ _ _ _ μ ν z bound mass
  have bigger : μ.toMeasure.real (ball z r) ≤ μ.toMeasure.real (ball z A) :=
    measureReal_mono (μ := μ.toMeasure) (ball_subset_ball (x := z) (le_max_left r _))
  have moved := measure_ball_le_measure_ball_add_wassersteinOnePrimal μ ν z pos
  rw [wassersteinOnePrimal_comm ν μ] at moved
  have rhs := moved.trans (add_le_add le_rfl (mul_le_mul_right bound (ENNReal.ofReal A)⁻¹))
  have realBound := ENNReal.toReal_mono (by finiteness) rhs
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal pos.le, ENNReal.coe_toReal] at realBound
  change β ≤ (μ.toMeasure (ball z r)).toReal at mass
  change (μ.toMeasure (ball z r)).toReal ≤ (μ.toMeasure (ball z A)).toReal at bigger
  change β / 2 ≤ (ν.toMeasure (ball z (2*A))).toReal
  rw [div_eq_inv_mul] at cost
  linarith

end RicciFlow.VolumeDichotomy
