/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.EulerCoefficient

/-! # The geometric angular trace coefficient and the translated squared radius -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- Logarithmic derivative of the squared round radius, expressed in scalar and slope. -/
def angularTraceCoefficient (R D : ℝ) : ℝ := (2 * R + D) / (3 * (1 - R))

/-- Uniform stability of the trace coefficient on a regular end. -/
theorem angularTraceCoefficient_difference {R D B P : ℝ}
    (hR : R ≤ 1 / 2) (hB : B ≤ 1 / 2) (hN : |2 * B + P| ≤ 3) :
    |angularTraceCoefficient R D - angularTraceCoefficient B P| ≤
      6 * (|R - B| + |D - P|) := by
  have hr : 0 < 1 - R := by linarith
  have hb : 0 < 1 - B := by linarith
  have hi {z : ℝ} (hz : z ≤ 1 / 2) : |(1 - z)⁻¹| ≤ 2 := by
    have hp : 0 < 1 - z := by linarith
    rw [abs_of_pos (inv_pos.mpr hp), inv_le_comm₀ hp (by norm_num)]
    linarith
  have he : angularTraceCoefficient R D - angularTraceCoefficient B P =
      (2 * (R - B) + (D - P)) * (1 - R)⁻¹ / 3 +
      (2 * B + P) * (R - B) * (1 - R)⁻¹ * (1 - B)⁻¹ / 3 := by
    unfold angularTraceCoefficient
    field_simp [hr.ne', hb.ne']
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h₀ := abs_add_le (2 * (R - B)) (D - P)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₀
  simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    _ ≤ (2 * |R - B| + |D - P|) * 2 / 3 + 3 * |R - B| * 2 * 2 / 3 := by
      gcongr <;> first | exact h₀ | exact hi hR | exact hi hB
    _ ≤ _ := by linarith only [abs_nonneg (R - B), abs_nonneg (D - P)]

/-- The trace coefficient of an exponentially matched scalar and radial slope differs
from the model by a uniform exponential error. -/
theorem tailExp_angularTraceCoefficient {E : Type*} {H : E → ℝ} {R D B P : E → ℝ}
    (hR : TailExp H (fun x => R x - B x)) (hD : TailExp H (fun x => D x - P x))
    (hhalf : ∀ᶠ x in comap H atTop, R x ≤ 1 / 2 ∧ B x ≤ 1 / 2 ∧ |2 * B x + P x| ≤ 3) :
    TailExp H (fun x => angularTraceCoefficient (R x) (D x) -
      angularTraceCoefficient (B x) (P x)) := by
  apply (hR.abs.add hD.abs).of_norm_le_mul (K := 6) (by norm_num)
  filter_upwards [hhalf] with x hx
  change |angularTraceCoefficient _ _ - angularTraceCoefficient _ _| ≤
    6 * abs (|R x - B x| + |D x - P x|)
  rw [abs_of_nonneg (show 0 ≤ |R x - B x| + |D x - P x| from add_nonneg (abs_nonneg _)
    (abs_nonneg _))]
  exact angularTraceCoefficient_difference hx.1 hx.2.1 hx.2.2

/-- The model angular area coefficient with the selected potential shift. -/
def shiftedRadiusSq (a : ℝ → ℝ) (c s : ℝ) := a (s + c) ^ 2

namespace RadialModel

variable {b f B : ℝ → ℝ} (h : RadialModel b f)

include h

/-- The asymptotic squared radius is unaffected at leading order by a finite phase. -/
theorem shiftedRadiusSq_limit (c : ℝ) :
    Tendsto (fun s => shiftedRadiusSq (sphereRadius b f) c s / (4 * s)) atTop (𝓝 1) := by
  have ht := h.sphereRadius_sq_div_potential.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have hdiv : Tendsto (fun s : ℝ => (s + c) / s) atTop (𝓝 1) := by
    have he := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
    have he' := (tendsto_const_nhds (x := (1 : ℝ))).add he
    rw [mul_zero, add_zero] at he'
    apply he'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    change 1 + c * s⁻¹ = _
    field_simp
  have hh := (ht.mul hdiv).div_const 4
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (-c), eventually_gt_atTop (0 : ℝ)] with s hs hp
  change sphereRadius b f (s + c) ^ 2 / (s + c) * ((s + c) / s) / 4 = _
  unfold shiftedRadiusSq
  field_simp [ne_of_gt (by linarith : 0 < s + c), hp.ne']

/-- On the tail the model squared radius and its inverse have polynomial bounds. -/
theorem shiftedRadiusSq_bounds (c : ℝ) :
    ∀ᶠ s : ℝ in atTop, 1 ≤ shiftedRadiusSq (sphereRadius b f) c s ∧
      shiftedRadiusSq (sphereRadius b f) c s ≤ s ^ 2 := by
  have hl := h.shiftedRadiusSq_limit c
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    hl.eventually (lt_mem_nhds (by norm_num : 1 / 2 < (1 : ℝ))),
    hl.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with s hs hlow hupp
  have hp : 0 < 4 * s := by linarith
  change (1 / 2 : ℝ) < shiftedRadiusSq (sphereRadius b f) c s / (4 * s) at hlow
  change shiftedRadiusSq (sphereRadius b f) c s / (4 * s) < 2 at hupp
  rw [lt_div_iff₀ hp] at hlow
  rw [div_lt_iff₀ hp] at hupp
  constructor
  · linarith
  · nlinarith only [hupp, mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hs)]

/-- The translated squared warping radius has exactly the model trace coefficient. -/
theorem shiftedRadiusSq_derivative (hB : ∀ r > 0, B (f r) = radialScalar f r) {s c : ℝ}
    (hz : 0 < s + c) :
    HasDerivAt (shiftedRadiusSq (sphereRadius b f) c)
      (angularTraceCoefficient (B (s + c)) (deriv B (s + c)) *
        shiftedRadiusSq (sphereRadius b f) c s) s := by
  have hD := ((h.sphereRadius_derivative hB hz).comp s ((hasDerivAt_id s).add_const c)).pow 2
  apply hD.congr_deriv
  unfold angularTraceCoefficient shiftedRadiusSq sphereLogSlope scalarState
  simp only [Function.comp_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [div_eq_mul_inv (2 * B (s + c) + deriv B (s + c)), mul_inv_rev]
  ring

end RadialModel
end BryantBlueprint
