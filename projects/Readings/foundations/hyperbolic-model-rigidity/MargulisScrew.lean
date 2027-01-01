/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! # A long tube and a hyperbolic cusp

Fermi coordinates in the radius-two hyperboloid give the meridian and axial
lengths of a tube about a geodesic. On bounded depths their length profiles
approach the exponential cusp profile as the outer radius tends to infinity.
-/

noncomputable section

open Real Filter Set
open scoped Topology

namespace RicciFlowStacksProject.HyperbolicTube

abbrev LorentzVector := Fin 4 → ℝ

/-- The ambient bilinear form, with time coordinate first. -/
def lorentz (u v : LorentzVector) : ℝ :=
  -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Radius-two hyperboloid coordinates. The axial parameter measures distance
along the central geodesic. -/
def tube (r θ z : ℝ) : LorentzVector :=
  ![2 * cosh (r/2) * cosh (z/2), 2 * sinh (r/2) * cos θ,
    2 * sinh (r/2) * sin θ, 2 * cosh (r/2) * sinh (z/2)]

private def radial (r θ z : ℝ) : LorentzVector :=
  ![sinh (r/2) * cosh (z/2), cosh (r/2) * cos θ,
    cosh (r/2) * sin θ, sinh (r/2) * sinh (z/2)]

private def angular (r θ : ℝ) : LorentzVector :=
  ![0, -(2 * sinh (r/2) * sin θ), 2 * sinh (r/2) * cos θ, 0]

private def axial (r z : ℝ) : LorentzVector :=
  ![cosh (r/2) * sinh (z/2), 0, 0, cosh (r/2) * cosh (z/2)]

private theorem half_deriv (s : ℝ) :
    HasDerivAt (fun x : ℝ => x/2) (1/2) s := (hasDerivAt_id s).div_const 2

private theorem radial_deriv (r θ z : ℝ) :
    HasDerivAt (fun x => tube x θ z) (radial r θ z) r := by
  apply hasDerivAt_pi.mpr
  intro j
  have hc := (half_deriv r).cosh
  have hs := (half_deriv r).sinh
  fin_cases j
  · change HasDerivAt (fun x => 2 * cosh (x/2) * cosh (z/2)) (sinh (r/2) * cosh (z/2)) r
    convert (hc.const_mul 2).mul_const (cosh (z/2)) using 1
    ring
  · change HasDerivAt (fun x => 2 * sinh (x/2) * cos θ) (cosh (r/2) * cos θ) r
    convert (hs.const_mul 2).mul_const (cos θ) using 1
    ring
  · change HasDerivAt (fun x => 2 * sinh (x/2) * sin θ) (cosh (r/2) * sin θ) r
    convert (hs.const_mul 2).mul_const (sin θ) using 1
    ring
  · change HasDerivAt (fun x => 2 * cosh (x/2) * sinh (z/2)) (sinh (r/2) * sinh (z/2)) r
    convert (hc.const_mul 2).mul_const (sinh (z/2)) using 1
    ring

private theorem angular_deriv (r θ z : ℝ) :
    HasDerivAt (fun x => tube r x z) (angular r θ) θ := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun x => 2 * sinh (r/2) * cos x) (-(2 * sinh (r/2) * sin θ)) θ
    convert (Real.hasDerivAt_cos θ).const_mul (2 * sinh (r/2)) using 1
    ring
  · exact (Real.hasDerivAt_sin θ).const_mul (2 * sinh (r/2))
  · exact hasDerivAt_const _ _

private theorem axial_deriv (r θ z : ℝ) :
    HasDerivAt (fun x => tube r θ x) (axial r z) z := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt (fun x => 2 * cosh (r/2) * cosh (x/2)) (cosh (r/2) * sinh (z/2)) z
    convert (half_deriv z).cosh.const_mul (2 * cosh (r/2)) using 1
    ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun x => 2 * cosh (r/2) * sinh (x/2)) (cosh (r/2) * cosh (z/2)) z
    convert (half_deriv z).sinh.const_mul (2 * cosh (r/2)) using 1
    ring

/-- The coordinate point is on the future radius-two sheet. -/
theorem on_hyperboloid (r θ z : ℝ) :
    lorentz (tube r θ z) (tube r θ z) = -4 ∧ 0 < tube r θ z 0 := by
  constructor
  · simp [lorentz, tube]
    linear_combination -4 * cosh (r/2)^2 * Real.cosh_sq_sub_sinh_sq (z/2)
      + 4 * sinh (r/2)^2 * Real.sin_sq_add_cos_sq θ - 4 * Real.cosh_sq_sub_sinh_sq (r/2)
  · change 0 < 2 * cosh (r/2) * cosh (z/2)
    positivity

/-- Computing the three actual partial derivatives gives the diagonal metric
dr² + 4 sinh²(r/2) dθ² + cosh²(r/2) dz², including the degenerate angular
coordinate at the core. -/
theorem fermi_metric (r θ z : ℝ) :
    let R := deriv (fun x => tube x θ z) r
    let A := deriv (fun x => tube r x z) θ
    let Z := deriv (fun x => tube r θ x) z
    lorentz R R = 1 ∧ lorentz A A = (2 * sinh (r/2))^2 ∧
      lorentz Z Z = cosh (r/2)^2 ∧
      lorentz R A = 0 ∧ lorentz R Z = 0 ∧ lorentz A Z = 0 := by
  dsimp only
  rw [(radial_deriv r θ z).deriv, (angular_deriv r θ z).deriv, (axial_deriv r θ z).deriv]
  dsimp [lorentz, radial, angular, axial, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(sinh (r/2))^2 * Real.cosh_sq_sub_sinh_sq (z/2)
      + cosh (r/2)^2 * Real.sin_sq_add_cos_sq θ + Real.cosh_sq_sub_sinh_sq (r/2)
  · linear_combination 4 * sinh (r/2)^2 * Real.sin_sq_add_cos_sq θ
  · linear_combination cosh (r/2)^2 * Real.cosh_sq_sub_sinh_sq (z/2)
  all_goals ring

/-- The shrinking angular slope and the surviving axial slope in an untwisted
cyclic quotient of period L. -/
def meridian (r : ℝ) : ℝ := 4 * π * sinh (r/2)

def longitude (L r : ℝ) : ℝ := L * cosh (r/2)

theorem at_core (L : ℝ) : meridian 0 = 0 ∧ longitude L 0 = L := by
  simp [meridian, longitude]

/-- The denominator is the value predicted by continuing a cusp from radius D
inward to depth s. This is an equality for the actual tube profile functions. -/
theorem relative_lengths {D L : ℝ} (hD : 0 < D) (hL : 0 < L) (s : ℝ) :
    meridian (D-s) / (meridian D * exp (-s/2)) =
      (1 - exp s * exp (-D)) / (1 - exp (-D)) ∧
    longitude L (D-s) / (longitude L D * exp (-s/2)) =
      (1 + exp s * exp (-D)) / (1 + exp (-D)) := by
  have hd : 0 < sinh (D / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hneg : 1 - exp (-D) ≠ 0 := ne_of_gt (sub_pos.mpr (by simpa using hD))
  have hpos : 1 + exp (-D) ≠ 0 := by positivity
  have hma : sinh ((D-s)/2) = exp (-s/2) * (sinh (D/2) -
      (exp s - 1) * exp (-D/2) / 2) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    rw [show (D-s)/2 = -s/2 + D/2 by ring, Real.exp_add]
    rw [show -(-s/2 + D/2) = -s/2 + s + (-D/2) by ring, Real.exp_add, Real.exp_add]
    rw [show -(D/2) = -D/2 by ring]
    ring
  have hla : cosh ((D-s)/2) = exp (-s/2) * (cosh (D/2) +
      (exp s - 1) * exp (-D/2) / 2) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    rw [show (D-s)/2 = -s/2 + D/2 by ring, Real.exp_add]
    rw [show -(-s/2 + D/2) = -s/2 + s + (-D/2) by ring, Real.exp_add, Real.exp_add]
    rw [show -(D/2) = -D/2 by ring]
    ring
  have rel : exp (-D) * exp (D/2) = exp (-D/2) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · unfold meridian
    rw [hma]
    field_simp [hd.ne', Real.pi_ne_zero, Real.exp_ne_zero, hneg]
    rw [Real.sinh_eq]
    rw [show -(D/2) = -D/2 by ring]
    linear_combination (exp s - 1) * rel
  · unfold longitude
    rw [hla]
    field_simp [hL.ne', (Real.cosh_pos _).ne', Real.exp_ne_zero, hpos]
    rw [Real.cosh_eq]
    rw [show -(D/2) = -D/2 by ring]
    linear_combination (1 - exp s) * rel

/-- At each fixed depth, both tube lengths agree asymptotically with the cusp
prediction as the outer torus moves farther from the central geodesic. -/
theorem cusp_on_fixed_depth {L : ℝ} (hL : 0 < L) (s : ℝ) :
    Tendsto (fun D => meridian (D-s) / (meridian D * exp (-s/2))) atTop (𝓝 1) ∧
    Tendsto (fun D => longitude L (D-s) / (longitude L D * exp (-s/2))) atTop (𝓝 1) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hp := (tendsto_const_nhds (x := exp s)).mul he
  have hn : Tendsto (fun D : ℝ => 1 - exp s * exp (-D)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have hd : Tendsto (fun D : ℝ => 1 - exp (-D)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hn' : Tendsto (fun D : ℝ => 1 + exp s * exp (-D)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hp
  have hd' : Tendsto (fun D : ℝ => 1 + exp (-D)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add he
  constructor
  · have ht := hn.div hd one_ne_zero
    rw [div_one] at ht
    exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun D h => (relative_lengths h hL s).1.symm)
  · have ht := hn'.div hd' one_ne_zero
    rw [div_one] at ht
    exact ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun D h => (relative_lengths h hL s).2.symm)

/-- One explicit error bound for both lengths and every depth in a fixed interval. -/
theorem uniform_cusp_error {D L s S : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hs : 0 ≤ s) (hsS : s ≤ S) :
    |meridian (D-s) / (meridian D * exp (-s/2)) - 1| ≤
      (exp S - 1) * exp (-D) / (1 - exp (-D)) ∧
    |longitude L (D-s) / (longitude L D * exp (-s/2)) - 1| ≤
      (exp S - 1) * exp (-D) / (1 - exp (-D)) := by
  obtain ⟨hm, hl⟩ := relative_lengths hD hL s
  rw [hm, hl]
  let a := exp (-D)
  have ha : 0 < a := Real.exp_pos _
  have hd : 0 < 1-a := sub_pos.mpr (by dsimp [a]; simpa using hD)
  have hp : 0 < 1+a := by linarith
  have hx : 1 ≤ exp s := by simpa using (Real.exp_le_exp.mpr hs)
  have hxy : (exp s - 1)*a ≤ (exp S - 1)*a :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr hsS) 1) ha.le
  have hn : 0 ≤ (exp s - 1)*a := mul_nonneg (sub_nonneg.mpr hx) ha.le
  have em : (1-exp s*a)/(1-a)-1 = -((exp s-1)*a)/(1-a) := by field_simp; ring
  have el : (1+exp s*a)/(1+a)-1 = (exp s-1)*a/(1+a) := by field_simp; ring
  change |(1-exp s*a)/(1-a)-1| ≤ _ ∧ |(1+exp s*a)/(1+a)-1| ≤ _
  rw [em, el, neg_div, abs_neg, abs_of_nonneg (div_nonneg hn hd.le),
    abs_of_nonneg (div_nonneg hn hp.le)]
  have bound := div_le_div_of_nonneg_right hxy hd.le
  exact ⟨bound, (div_le_div_of_nonneg_left hn hd (by linarith : 1-a ≤ 1+a)).trans bound⟩

end RicciFlowStacksProject.HyperbolicTube

end

/-! # The displacement of powers in a nonsingular Margulis tube

The book uses curvature −1/4. We evaluate a genuine Lorentz boost and
spatial rotation, iterate the map, and derive its radial displacement
threshold. A totally geodesic upper half-plane supplies actual metric
distances for a half-turn screw whose square detects the thin point.
-/

set_option autoImplicit false
noncomputable section

open Real Filter Set RicciFlowStacksProject.HyperbolicTube
open scoped Topology UpperHalfPlane
namespace RicciFlow.Geometrization.MargulisScrew

/-- A boost along the axis by length L and a spatial rotation by α. -/
def screw (L α : ℝ) (p : LorentzVector) : LorentzVector :=
  ![cosh (L/2)*p 0 + sinh (L/2)*p 3,
    cos α*p 1 - sin α*p 2, sin α*p 1 + cos α*p 2,
    sinh (L/2)*p 0 + cosh (L/2)*p 3]

private theorem apply_screw (L α r θ z : ℝ) :
    screw L α (tube r θ z) = tube r (θ+α) (z+L) := by
  ext j
  fin_cases j <;>
    simp [screw, tube, add_div, cosh_add, sinh_add, cos_add, sin_add] <;> ring

/-- The actual n-fold transformation rotates by nα and advances by nL. -/
-- BEGIN READER repeated_screw
theorem repeated_screw (L α r θ z : ℝ) (n : ℕ) :
    (screw L α)^[n] (tube r θ z) = tube r (θ+n*α) (z+n*L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, apply_screw, Nat.cast_succ]
    congr 1 <;> ring
-- END READER repeated_screw

/-- The normalized negative Lorentz inner product of one point and its
n-fold translate. It equals cosh of half the hyperbolic distance. -/
-- BEGIN READER screw_displacement_cosine
theorem screw_displacement_cosine (L α r θ z : ℝ) (n : ℕ) :
    -lorentz (tube r θ z) ((screw L α)^[n] (tube r θ z)) / 4 =
      cosh (n*L/2) + (cosh (n*L/2) - cos (n*α)) * sinh (r/2)^2 := by
  rw [repeated_screw]
  have axial := cosh_sub ((z+n*L)/2) (z/2)
  have angular := cos_sub (θ+n*α) θ
  rw [show (z+n*L)/2-z/2 = n*L/2 by ring] at axial
  rw [show θ+n*α-θ = n*α by ring] at angular
  dsimp [lorentz, tube, Matrix.vecHead, Matrix.vecTail]
  linear_combination -cosh (r/2)^2 * axial + sinh (r/2)^2 * angular +
    cosh (n*L/2) * cosh_sq_sub_sinh_sq (r/2)
-- END READER screw_displacement_cosine

/-- For any positive power the signs of both sides are controlled. The
displacement at any radius is at least that on the core, and being
below the cutoff is precisely an explicit squared radial inequality. -/
-- BEGIN READER radial_thin_test
theorem radial_thin_test {L : ℝ} (hL : 0 < L) (α r θ z μ : ℝ) {n : ℕ} (hn : 0 < n) :
    let value := -lorentz (tube r θ z) ((screw L α)^[n] (tube r θ z)) / 4
    cosh (n*L/2) ≤ value ∧
      (value < cosh (μ/2) ↔ sinh (r/2)^2 <
        (cosh (μ/2)-cosh (n*L/2)) / (cosh (n*L/2)-cos (n*α))) := by
  have h : 0 < (n : ℝ)*L/2 := by positivity
  have c : 0 < cosh (n*L/2) - cos (n*α) :=
    sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr h.ne'))
  dsimp only
  rw [screw_displacement_cosine]
  constructor
  · nlinarith [mul_nonneg c.le (sq_nonneg (sinh (r/2)))]
  · rw [lt_div_iff₀ c]
    constructor <;> intro hh <;> linarith [mul_comm (cosh (n*L/2)-cos (n*α)) (sinh (r/2)^2)]
-- END READER radial_thin_test

/-- In the invariant upper half-plane the half-turn reverses the horizontal
coordinate. The axial translation is dilation by exp(L/2). -/
def halfTurn (L : ℝ) (z : ℍ) : ℍ :=
  ⟨⟨-exp (L/2)*z.re, exp (L/2)*z.im⟩, mul_pos (exp_pos _) z.im_pos⟩

/-- The marked point with Euclidean height one and hyperbolic distance r
from the axis in the book's radius-two normalization (r nonnegative). -/
def marked (r : ℝ) : ℍ := ⟨⟨sinh (r/2),1⟩, by norm_num⟩

private theorem halfTurn_continuous {X : Type*} [TopologicalSpace X]
    {L : X → ℝ} {p : X → ℍ} (hL : Continuous L) (hp : Continuous p) :
    Continuous (fun x => halfTurn (L x) (p x)) := by
  apply Continuous.upperHalfPlaneMk
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The screw on the invariant totally geodesic plane preserves its actual
upper half-plane metric, including the horizontal reflection. -/
-- BEGIN READER half_turn_isometry
theorem half_turn_isometry (L : ℝ) : Isometry (halfTurn L) := by
  apply Isometry.of_dist_eq
  intro p q
  apply cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
  change ((-exp (L/2)*p.re - -exp (L/2)*q.re)^2 + (exp (L/2)*p.im)^2 +
      (exp (L/2)*q.im)^2) / (2*(exp (L/2)*p.im)*(exp (L/2)*q.im)) = _
  field_simp [(exp_pos (L/2)).ne', p.im_ne_zero, q.im_ne_zero]
  ring
-- END READER half_turn_isometry

/-- A point of the vertical axis at height h. -/
def axisPoint (h : ℝ) (hh : 0 < h) : ℍ := ⟨⟨0,h⟩,hh⟩

/-- In the radius-two metric the mark is precisely r from the axis:
every axis point is at least that far, with an explicit perpendicular foot. -/
-- BEGIN READER marked_axis_distance
theorem marked_axis_distance {r : ℝ} (hr : 0 ≤ r) :
    (∀ h (hh : 0 < h), r ≤ 2 * dist (marked r) (axisPoint h hh)) ∧
    2 * dist (marked r) (axisPoint (cosh (r/2)) (cosh_pos _)) = r := by
  have hhalf : 0 ≤ r/2 := by positivity
  constructor
  · intro h hh
    have hc : cosh (r/2) ≤ cosh (dist (marked r) (axisPoint h hh)) := by
      rw [UpperHalfPlane.cosh_dist']
      change cosh (r/2) ≤ ((sinh (r/2)-0)^2+1^2+h^2)/(2*1*h)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (h-cosh (r/2)), cosh_sq_sub_sinh_sq (r/2)]
    have d := cosh_le_cosh.mp hc
    rw [abs_of_nonneg hhalf, abs_of_nonneg dist_nonneg] at d
    linarith
  · have hc : cosh (dist (marked r) (axisPoint (cosh (r/2)) (cosh_pos _))) = cosh (r/2) := by
      rw [UpperHalfPlane.cosh_dist']
      change ((sinh (r/2)-0)^2+1^2+cosh (r/2)^2)/(2*1*cosh (r/2)) = _
      rw [div_eq_iff (by positivity)]
      nlinarith [cosh_sq_sub_sinh_sq (r/2)]
    have d := cosh_strictMonoOn.injOn dist_nonneg hhalf hc
    linarith
-- END READER marked_axis_distance

private theorem reflected_distance {r : ℝ} (hr : 0 ≤ r) :
    dist (marked r) (halfTurn 0 (marked r)) = r := by
  have h : cosh (dist (marked r) (halfTurn 0 (marked r))) = cosh r := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [marked, UpperHalfPlane.mk_re, halfTurn, zero_div, exp_zero, neg_mul, one_mul,
      UpperHalfPlane.mk_im, mul_one, sub_neg_eq_add, one_pow]
    calc
      _ = cosh (2*(r/2)) := by
        rw [cosh_two_mul]
        nlinarith [cosh_sq_sub_sinh_sq (r/2)]
      _ = _ := by rw [show 2*(r/2) = r by ring]
  exact cosh_strictMonoOn.injOn dist_nonneg hr h

/-- Actual distances on the invariant geodesic plane. Multiplication by
two changes Mathlib's unit-curvature metric to the book's metric. -/
-- BEGIN READER half_turn_limits
theorem half_turn_limits {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun L : ℝ => 2 * dist (marked r) (halfTurn L (marked r)))
      (𝓝 0) (𝓝 (2*r)) ∧
    Tendsto (fun L : ℝ => 2 * dist (marked r) (halfTurn L (halfTurn L (marked r))))
      (𝓝 0) (𝓝 0) := by
  have hf : Continuous (fun L : ℝ => halfTurn L (marked r)) :=
    halfTurn_continuous continuous_id continuous_const
  have hg := halfTurn_continuous continuous_id hf
  have twice : halfTurn 0 (halfTurn 0 (marked r)) = marked r := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [halfTurn, marked]
  have fcont : Continuous (fun L : ℝ => 2 * dist (marked r) (halfTurn L (marked r))) :=
    continuous_const.mul (continuous_const.dist hf)
  have gcont : Continuous (fun L : ℝ => 2 * dist (marked r) (halfTurn L (halfTurn L (marked r)))) :=
    continuous_const.mul (continuous_const.dist hg)
  constructor
  · have f0 : Tendsto (fun L : ℝ => 2 * dist (marked r) (halfTurn L (marked r)))
        (𝓝 0) (𝓝 (2 * dist (marked r) (halfTurn 0 (marked r)))) := fcont.continuousAt
    simpa only [reflected_distance hr] using f0
  · have g0 : Tendsto (fun L : ℝ => 2 * dist (marked r) (halfTurn L (halfTurn L (marked r))))
        (𝓝 0) (𝓝 (2 * dist (marked r) (halfTurn 0 (halfTurn 0 (marked r))))) :=
      gcont.continuousAt
    simpa only [twice, dist_self, mul_zero] using g0
-- END READER half_turn_limits

/-- Every fixed positive displacement threshold admits examples having
short square displacement and long generator displacement. -/
-- BEGIN READER square_detects_thin_point
theorem square_detects_thin_point {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ L in 𝓝[>] (0 : ℝ),
      μ < 2 * dist (marked μ) (halfTurn L (marked μ)) ∧
        2 * dist (marked μ) (halfTurn L (halfTurn L (marked μ))) < μ := by
  obtain ⟨first,second⟩ := half_turn_limits hμ.le
  exact ((first.eventually_const_lt (by linarith : μ < 2*μ)).and
    (second.eventually_lt_const hμ)).filter_mono nhdsWithin_le_nhds
-- END READER square_detects_thin_point

end RicciFlow.Geometrization.MargulisScrew

#print axioms RicciFlow.Geometrization.MargulisScrew.repeated_screw
#print axioms RicciFlow.Geometrization.MargulisScrew.screw_displacement_cosine
#print axioms RicciFlow.Geometrization.MargulisScrew.radial_thin_test
#print axioms RicciFlow.Geometrization.MargulisScrew.half_turn_isometry
#print axioms RicciFlow.Geometrization.MargulisScrew.marked_axis_distance
#print axioms RicciFlow.Geometrization.MargulisScrew.half_turn_limits
#print axioms RicciFlow.Geometrization.MargulisScrew.square_detects_thin_point
