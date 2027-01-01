import FlatTurn
import SphereMoments
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-! A smooth vector field in an orthonormal frame near an isolated flat zero.
The angle on the sphere of radius r is y₁/r³. -/

open scoped ContDiff Real
open Metric Real
noncomputable section
namespace IndexTheory.AngularLimit

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1

def amplitude (t : ℝ) := √(1/2 + t/4)
def height (t : ℝ) := √(1/2 - t/4)

/-- Components in the oriented orthonormal frame, in the order 1,2,3,4. -/
def direction (t h : ℝ) : Fin 4 → ℝ :=
  ![amplitude t * cos h, amplitude t * sin h, height t, 0]

theorem height_pos {t : ℝ} (ht : |t| < 1) : 0 < height t := by
  exact Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).2])

theorem amplitude_pos {t : ℝ} (ht : |t| < 1) : 0 < amplitude t := by
  exact Real.sqrt_pos.mpr (by linarith [(abs_lt.mp ht).1])

theorem direction_unit {t : ℝ} (ht : |t| < 1) (h : ℝ) :
    ∑ i, (direction t h i)^2 = 1 := by
  have hp := sq_sqrt (show 0 ≤ 1/2 + t/4 by linarith [(abs_lt.mp ht).1])
  have hm := sq_sqrt (show 0 ≤ 1/2 - t/4 by linarith [(abs_lt.mp ht).2])
  simp [Fin.sum_univ_succ, direction, amplitude, height, mul_pow, hp, hm, -one_div]
  linear_combination (1/2 + t/4) * sin_sq_add_cos_sq h

def field (x : V) : Fin 4 → ℝ :=
  expNegInvGlue (‖x‖ ^ 4) • direction (x 1) (x 0 / ‖x‖ ^ 4)

private theorem coord_bound (x : V) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- Smoothness includes the center, where the angle does not extend continuously. -/
theorem smooth_field : ContDiffOn ℝ ∞ field (ball 0 1) := by
  intro x hx
  have h : |x 1| < 1 := (coord_bound x 1).trans_lt (by simpa [mem_ball] using hx)
  have hs : ContDiff ℝ ∞ (fun z : V => ‖z‖^4) := by
    simp_rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (contDiff_norm_sq ℝ (E := V)).pow 2
  have hu : ContDiff ℝ ∞ (fun z : V => z 0) := by fun_prop
  have ha : ContDiffAt ℝ ∞ (fun z : V => amplitude (z 1)) x :=
    ContDiffAt.sqrt (by fun_prop) (by linarith [(abs_lt.mp h).1])
  have hb : ContDiffAt ℝ ∞ (fun z : V => height (z 1)) x :=
    ContDiffAt.sqrt (by fun_prop) (by linarith [(abs_lt.mp h).2])
  have hp := hs.prodMk hu
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · convert! ha.mul (smooth_flat_turn.1.comp hp).contDiffAt using 1
    funext z
    simp [field, direction, mul_left_comm]
  · convert! ha.mul (smooth_flat_turn.2.comp hp).contDiffAt using 1
    funext z
    simp [field, direction, mul_left_comm]
  · exact (expNegInvGlue.contDiff.comp hs).contDiffAt.mul hb
  · simp [field, direction]
    exact contDiffAt_const

theorem zero_set {x : V} (hx : x ∈ ball (0 : V) 1) :
    field x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hne
    have ht := (coord_bound x 1).trans_lt (show ‖x‖ < 1 by simpa [mem_ball] using hx)
    have hp : 0 < field x 2 :=
      mul_pos (expNegInvGlue.pos_of_pos (pow_pos (norm_pos_iff.mpr hne) _)) (height_pos ht)
    rw [h] at hp
    exact lt_irrefl _ hp
  · rintro rfl
    simp [field]

theorem on_sphere {r : ℝ} (hr : 0 < r) (y : S) :
    field (r • y.val) =
    expNegInvGlue (r^4) • direction (r * y.val 1) (y.val 0 / r^3) := by
  have h : ‖r • y.val‖ = r := by simp [norm_smul, abs_of_pos hr]
  unfold field
  rw [h, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  field_simp

theorem latitude {r : ℝ} (hr : 0 < r) (hs : r < 1) (y : S) :
    |r * y.val 1| < 1 := by
  have h : |y.val 1| ≤ 1 := by simpa using coord_bound y.val 1
  rw [abs_mul, abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le h).trans_lt hs

end IndexTheory.AngularLimit
