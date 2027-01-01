/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SublevelIntegral

/-!
# Power-weighted ball integrals and annuli

Fubini evaluates the integral over radii of a cumulative ball integral. The
formula is valid for signed integrable densities and arbitrary S-finite metric
measures, including measures charging the inner or outer sphere.
-/
open Set Filter
namespace MeasureTheory
variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α} [SFinite μ]

/-- Power-weighted cumulative ball integrals equal endpoint terms plus an annular integral. -/
theorem integral_rpow_mul_integral_ball {f : α → ℝ} (a : α) {p s r : ℝ}
    (hf : IntegrableOn f (Metric.ball a r) μ) (hp : 0 < p) (hs : 0 < s) (hsr : s ≤ r) :
    p * (∫ t in s..r, t ^ (-p - 1) * ∫ x in Metric.ball a t, f x ∂μ) =
      s ^ (-p) * (∫ x in Metric.ball a s, f x ∂μ) -
        r ^ (-p) * (∫ x in Metric.ball a r, f x ∂μ) +
        ∫ x in Metric.ball a r \ Metric.ball a s, dist x a ^ (-p) * f x ∂μ := by
  have hq : Measurable (fun x : α => dist x a) := by fun_prop
  have hqr : ∀ᵐ x ∂μ.restrict (Metric.ball a r), dist x a ≤ r := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (Metric.mem_ball.mp hx).le
  have hh := integral_rpow_mul_integral_sublevel hf hq hp hs hsr hqr
  have hinner (t : ℝ) (ht : t ≤ r) :
      (∫ x in {x | dist x a < t}, f x ∂μ.restrict (Metric.ball a r)) =
        ∫ x in Metric.ball a t, f x ∂μ := by
    change (∫ x in Metric.ball a t, f x ∂μ.restrict (Metric.ball a r)) = _
    rw [Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (Metric.ball_subset_ball ht)]
  have hleft : (∫ t in Ioc s r, t ^ (-p - 1) *
      ∫ x in {x | dist x a < t}, f x ∂μ.restrict (Metric.ball a r)) =
        ∫ t in s..r, t ^ (-p - 1) * ∫ x in Metric.ball a t, f x ∂μ := by
    rw [intervalIntegral.integral_of_le hsr]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hinner t ht.2]
  have hright : (∫ x in {x | s ≤ dist x a}, dist x a ^ (-p) * f x
      ∂μ.restrict (Metric.ball a r)) =
      ∫ x in Metric.ball a r \ Metric.ball a s, dist x a ^ (-p) * f x ∂μ := by
    rw [Measure.restrict_restrict (measurableSet_le measurable_const hq)]
    have hset : {x | s ≤ dist x a} ∩ Metric.ball a r =
        Metric.ball a r \ Metric.ball a s := by
      ext x
      change (s ≤ dist x a ∧ dist x a < r) ↔ dist x a < r ∧ ¬dist x a < s
      rw [not_lt]
      exact and_comm
    rw [hset]
  rw [hleft, hinner s hsr, hright] at hh
  exact hh
end MeasureTheory
