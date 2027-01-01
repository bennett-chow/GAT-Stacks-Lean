/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized ball masses with the energy scaling exponent

The exact Haar-volume formula converts an open-ball
power law of degree dim(E)-2 into equality of squared-radius normalized masses.
Centers need not agree. The only restrictions on the radii are positivity;
there is no hidden requirement that the smaller radius be used first.
-/

open MeasureTheory Metric
namespace MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Energy-degree ball scaling is exactly constancy of the squared-radius
normalized mass, with respect to any Haar measure on the source. -/
theorem sq_mul_measureReal_ball_div_eq_of_rpow
    (ν ρ : Measure E) [IsAddHaarMeasure ρ] {a b : E} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hν : ν.real (ball a s) = (s / t) ^ ((Module.finrank ℝ E : ℝ) - 2) *
      ν.real (ball b t)) :
    s ^ 2 * ν.real (ball a s) / ρ.real (ball a s) =
      t ^ 2 * ν.real (ball b t) / ρ.real (ball b t) := by
  have hm (c : E) (r : ℝ) (hr : 0 < r) :
      ρ.real (ball c r) = r ^ Module.finrank ℝ E * ρ.real (ball (0 : E) 1) := by
    rw [measureReal_def, addHaar_ball_of_pos ρ c hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hν, hm a s hs, hm b t ht, Real.div_rpow hs.le ht.le,
    Real.rpow_sub hs, Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_two, Real.rpow_two]
  field_simp

end MeasureTheory.Measure
