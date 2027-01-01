/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# measurability of the Jones number in the radius

The unnormalized infimum is monotone since every competitor integral is.
This proves radial measurability without replacing the genuine affine-plane
infimum by a countable surrogate or imposing finite mass.
-/

open Set Metric MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The actual squared Jones number is measurable as a function of radius,
for an arbitrary measure. No finite-mass or competitor-existence premise is
needed; all values and infima retain their extended nonnegative meaning. -/
theorem Measure.measurable_jonesBetaSq_radius (μ : Measure E) (k : ℕ) (x : E) :
    Measurable (fun r : ℝ => μ.jonesBetaSq k x r) := by
  let F (r : ℝ) : ℝ≥0∞ :=
    ⨅ (Q : AffineSubspace ℝ E) (_ : (Q : Set E).Nonempty)
      (_ : FiniteDimensional ℝ Q.direction) (_ : Module.finrank ℝ Q.direction = k),
        ∫⁻ y in ball x r, ENNReal.ofReal (infDist y (Q : Set E) ^ 2) ∂μ
  have hF : Monotone F := by
    intro r s hrs
    exact iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
      iInf_mono fun _ => lintegral_mono_set (ball_subset_ball hrs)
  exact ((measurable_id.ennreal_ofReal).inv.pow_const (k + 2)).mul hF.measurable

end MeasureTheory
