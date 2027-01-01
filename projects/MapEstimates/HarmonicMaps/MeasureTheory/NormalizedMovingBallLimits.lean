/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.FiniteMeasureContinuitySets
import HarmonicMaps.MeasureTheory.Average

/-!
# Normalized masses of moving balls

Weak finite-measure convergence and a null limiting
sphere give convergence of the squared-radius normalized mass. The denominator
is the actual Haar volume of the moving ball; its positivity and convergence
follow from the positive limiting radius and the finite-dimensional ball law.
-/

open Filter Set Metric
open scoped Topology
namespace MeasureTheory.FiniteMeasure
variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {l : Filter J} {μs : J → FiniteMeasure E} {μ : FiniteMeasure E}
  {centers : J → E} {a : E} {radii : J → ℝ} {r : ℝ}

/-- Normalized moving-ball masses converge at a positive limiting radius whose
sphere is null. Both the center and radius may vary, with no support assumption. -/
theorem tendsto_sq_mul_measureReal_ball_div_of_null_sphere
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (hμ : Tendsto μs l (𝓝 μ)) (ha : Tendsto centers l (𝓝 a))
    (hr : Tendsto radii l (𝓝 r)) (hrpos : 0 < r)
    (hnull : (μ : Measure E) (sphere a r) = 0) :
    Tendsto (fun i => (radii i) ^ 2 *
      (μs i : Measure E).real (ball (centers i) (radii i)) /
        ρ.real (ball (centers i) (radii i))) l
      (𝓝 (r ^ 2 * (μ : Measure E).real (ball a r) / ρ.real (ball a r))) := by
  have hm (b : E) (t : ℝ) (ht : 0 < t) :
      ρ.real (ball b t) = t ^ Module.finrank ℝ E * ρ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos ρ b ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hv : Tendsto (fun i => ρ.real (ball (centers i) (radii i))) l
      (𝓝 (ρ.real (ball a r))) := by
    rw [hm a r hrpos]
    apply ((hr.pow _).mul_const (ρ.real (ball (0 : E) 1))).congr'
    filter_upwards [hr.eventually_const_lt hrpos] with i hi
    exact (hm (centers i) (radii i) hi).symm
  have hvpos : 0 < ρ.real (ball a r) := ENNReal.toReal_pos
    (Metric.measure_ball_pos ρ a hrpos).ne'
    (measure_ball_lt_top (μ := ρ) (x := a) (r := r)).ne
  exact ((hr.pow 2).mul
    (tendsto_measureReal_ball_of_null_sphere hμ ha hr hnull)).div hv hvpos.ne'

end MeasureTheory.FiniteMeasure
