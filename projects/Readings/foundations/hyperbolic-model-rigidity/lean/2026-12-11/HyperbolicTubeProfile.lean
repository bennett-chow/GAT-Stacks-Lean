/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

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
