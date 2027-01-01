/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.RadialFuchsian

/-! # Distance-coordinate equations at the four-dimensional Bryant tip

The warping and potential in signed distance are `r A(r²)` and `B(r²)`.
Here the factor three is the dimension of the round orbit. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantFour

/-- The two regular squared-distance equations, evaluated away from zero. -/
def TipEquations (A B : ℝ → ℝ) (s : ℝ) : Prop :=
  let C := radialProfileSlope A
  let z := radialSolitonMomentum A B
  2 * s * deriv C s = (2 - 2 * (C s) ^ 2 + C s * z s) / A s ∧
  2 * s * deriv z s = (6 - 6 * (C s) ^ 2 + 4 * C s * z s) / A s

/-- Signed-distance potential induced by a smooth squared-distance profile. -/
def tipPotential (B : ℝ → ℝ) (r : ℝ) := B (r ^ 2)

private theorem square_deriv (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  simpa using (hasDerivAt_pow 2 r)

/-- First derivative of the warping at any point where the squared-distance profile is regular. -/
theorem tipWarp_deriv {A : ℝ → ℝ} {r : ℝ} (ha : DifferentiableAt ℝ A (r ^ 2)) :
    HasDerivAt (radialProfileWarping A) (radialProfileSlope A (r ^ 2)) r := by
  convert (hasDerivAt_id r).mul (ha.hasDerivAt.comp_of_eq r (square_deriv r) rfl) using 1
  · rfl
  · dsimp [radialProfileSlope]
    ring

/-- First derivative of the signed-distance potential. -/
theorem tipPotential_deriv {B : ℝ → ℝ} {r : ℝ} (hb : DifferentiableAt ℝ B (r ^ 2)) :
    HasDerivAt (tipPotential B) (2 * r * deriv B (r ^ 2)) r := by
  convert hb.hasDerivAt.comp_of_eq r (square_deriv r) rfl using 1
  · rfl
  · ring

private theorem warp_slope_germ {A : ℝ → ℝ} {r : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ A U) (hr : r ^ 2 ∈ U) :
    deriv (radialProfileWarping A) =ᶠ[𝓝 r] fun x => radialProfileSlope A (x ^ 2) := by
  filter_upwards [(continuousAt_id.pow 2).eventually (hU.mem_nhds hr)] with x hx
  exact (tipWarp_deriv ((ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).deriv

private theorem potential_slope_germ {B : ℝ → ℝ} {r : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) (hr : r ^ 2 ∈ U) :
    deriv (tipPotential B) =ᶠ[𝓝 r] fun x => 2 * x * deriv B (x ^ 2) := by
  filter_upwards [(continuousAt_id.pow 2).eventually (hU.mem_nhds hr)] with x hx
  exact (tipPotential_deriv ((hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).deriv

/-- Second derivative of the warping in terms of the slope of the squared-distance profile. -/
theorem tipWarp_second {A : ℝ → ℝ} {r : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ A U) (hr : r ^ 2 ∈ U) :
    deriv (deriv (radialProfileWarping A)) r = 2 * r * deriv (radialProfileSlope A) (r ^ 2) := by
  have hd := hasDerivAt_radialProfileSlope ((ha.contDiffAt (hU.mem_nhds hr)).of_le (by simp))
  rw [(warp_slope_germ hU ha hr).deriv_eq]
  exact ((hd.differentiableAt.hasDerivAt.comp_of_eq r (square_deriv r) rfl).deriv).trans
    (mul_comm ..)

/-- Second derivative of the signed-distance potential. -/
theorem tipPotential_second {B : ℝ → ℝ} {r : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ B U) (hr : r ^ 2 ∈ U) :
    deriv (deriv (tipPotential B)) r =
      2 * deriv B (r ^ 2) + 4 * r ^ 2 * deriv (deriv B) (r ^ 2) := by
  have hBs := (hb.deriv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hr)
  have hbd := hBs.differentiableAt (by simp)
  rw [(potential_slope_germ hU hb hr).deriv_eq]
  have h := ((hasDerivAt_id r).const_mul 2).mul (hbd.hasDerivAt.comp_of_eq r (square_deriv r) rfl)
  exact h.deriv.trans (by dsimp; ring)

/-- The regular tip equations imply both soliton equations in physical distance. -/
theorem distance_equations {A B : ℝ → ℝ} {r : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ A U) (hb : ContDiffOn ℝ ∞ B U)
    (hr : 0 < r) (hs : r ^ 2 ∈ U) (hA : 0 < A (r ^ 2)) (he : TipEquations A B (r ^ 2)) :
    let b := radialProfileWarping A
    let F := tipPotential B
    deriv (deriv F) r = 3 * deriv (deriv b) r / b r ∧
    deriv F r * b r * deriv b r = b r * deriv (deriv b) r - 2 * (1 - (deriv b r) ^ 2) := by
  have hAa := (ha.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have hBa := (hb.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  obtain ⟨hc, hz⟩ := he
  dsimp only at hc hz ⊢
  rw [(hasDerivAt_radialSolitonMomentum hAa ((hb.contDiffAt (hU.mem_nhds hs)).of_le
    (by simp))).deriv] at hz
  rw [tipWarp_second hU ha hs, tipPotential_second hU hb hs, (tipWarp_deriv hAa).deriv,
    (tipPotential_deriv hBa).deriv]
  have hn := hA.ne'
  have hrn := hr.ne'
  field_simp [hn] at hc hz
  dsimp only [radialProfileWarping, radialProfileSlope, radialSolitonMomentum] at hc hz ⊢
  constructor
  · field_simp [hrn, hn]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hrn) hn)
    linear_combination hz - 3 * hc
  · linear_combination -hc

end BryantFour
