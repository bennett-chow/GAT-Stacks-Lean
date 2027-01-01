/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.MassCoordinateJets
import RicciFlow.Geometry.Metric.RadialOriginRicci
import RicciFlow.Geometry.Metric.RadialOriginHessian
import RicciFlow.Geometry.Metric.RadialOriginCompleteness

/-! # The normalized Bryant metric from its radial profiles

The module `Bryant.Four.Existence` constructs the smooth distance profiles and their radial
bounds. The scale and potential sign are fixed by `ClassicalBryantProfiles.normalized_model`.
The Cartesian Ricci and Hessian formulas establish the intrinsic soliton equation at all
points, including the tip.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

/-- Witness returned by the classical four-dimensional Bryant construction and radial
estimates. The two smooth functions use squared distance as argument. -/
structure BryantModel where
  A : ℝ → ℝ
  V : ℝ → ℝ
  smoothA : ContDiff ℝ ∞ A
  smoothV : ContDiff ℝ ∞ V
  unitA : A 0 = 1
  positiveA : ∀ s, 0 < A s
  radial : RadialModel (radialProfileWarping A) (fun r => V (r ^ 2))

namespace BryantModel
variable (m : BryantModel)

/-- Model warping as a function of signed geodesic distance. -/
abbrev warp := radialProfileWarping m.A

/-- Model potential as a function of signed geodesic distance. -/
abbrev radialPotential (r : ℝ) := m.V (r ^ 2)

/-- The normal-coordinate Riemannian metric on the actual four-space. -/
def metric := radialOriginMetric (E := Euc 4) m.A m.smoothA m.unitA
  (fun s _ => (m.positiveA s).ne')

/-- The smooth model potential on the same four-space. -/
def potential := radialOriginPotential (E := Euc 4) m.V m.smoothV

private theorem radialPotential_second (r : ℝ) :
    deriv (deriv m.radialPotential) r = 2 * deriv m.V (r ^ 2) +
      4 * r ^ 2 * deriv (deriv m.V) (r ^ 2) := by
  have hV := (m.smoothV.deriv' (n := ∞)).differentiable (by simp) (r ^ 2)
  have hh := ((hasDerivAt_id r).const_mul 2).mul
    (hV.hasDerivAt.comp (h := fun t : ℝ => t ^ 2) r ((hasDerivAt_id r).pow 2))
  have hd := hh.congr_of_eventuallyEq
    (Eventually.of_forall (RadialModel.radial_slope_squared m.smoothV (fun _ => rfl)))
  rw [hd.deriv]
  dsimp
  ring

private theorem radial_algebra {r : ℝ} (hr : 0 < r) :
    let s := r ^ 2
    let L := radialOriginRadialRmCoeff m.A s
    let A := m.A s
    let C := radialProfileSlope m.A s
    let v := deriv m.V s
    3 * L = A ^ 2 * (2 * v + 4 * s * deriv (deriv m.V) s) ∧
    s * L + 2 * (1 - C ^ 2) = s * (2 * A * C * v) := by
  have hrad := m.radial.radial r hr
  have htan := m.radial.tangential r hr
  change deriv (deriv m.radialPotential) r = _ at hrad
  rw [m.radialPotential_second, deriv_deriv_radialProfileWarping m.smoothA] at hrad
  rw [RadialModel.radial_slope_squared m.smoothV (fun _ => rfl),
    deriv_radialProfileWarping m.smoothA, deriv_deriv_radialProfileWarping m.smoothA] at htan
  dsimp only [radialProfileWarping] at hrad htan
  have hden := (m.positiveA (r ^ 2)).ne'
  field_simp [hr.ne', hden] at hrad
  dsimp only [radialOriginRadialRmCoeff]
  constructor
  · linear_combination -(m.A (r ^ 2)) * hrad
  · linear_combination -htan

/-- The cubically normalized distance warping begins with `r - r³/72`. The coefficient
follows from the radial soliton equation and the potential Hessian at the fixed tip. -/
theorem warp_first_tip : deriv m.A 0 = -(1 / 72) := by
  have hR (r : ℝ) (hr : 0 < r) := (m.radial_algebra hr).1
  let lhs := fun r : ℝ => 3 * radialOriginRadialRmCoeff m.A (r ^ 2)
  let rhs := fun r : ℝ => m.A (r ^ 2) ^ 2 *
    (2 * deriv m.V (r ^ 2) + 4 * r ^ 2 * deriv (deriv m.V) (r ^ 2))
  have hc : Continuous lhs :=
    continuous_const.mul ((contDiff_radialOriginRadialRmCoeff m.smoothA).continuous.comp
      (continuous_id.pow 2))
  have hd : Continuous rhs := ((m.smoothA.continuous.comp (continuous_id.pow 2)).pow 2).mul
    ((continuous_const.mul ((m.smoothV.deriv' (n := ∞)).continuous.comp (continuous_id.pow 2))).add
      ((continuous_const.mul (continuous_id.pow 2)).mul
        (((m.smoothV.deriv' (n := ∞)).deriv' (n := ∞)).continuous.comp (continuous_id.pow 2))))
  have he : EqOn lhs rhs (Ioi 0) := fun r hr => hR r hr
  have hz := he.closure hc hd (x := 0) (by simp)
  have hv := m.radial.squared_potential_slope_tip m.smoothV (fun _ => rfl)
  dsimp [lhs, rhs] at hz
  norm_num [radialOriginRadialRmCoeff, m.unitA, hv] at hz
  linarith

private theorem radial_coefficients {r : ℝ} (hr : 0 < r) :
    let s := r ^ 2
    let L := radialOriginRadialRmCoeff m.A s
    let P := m.A s ^ 2
    let K := radialOriginTangentialRmCoeff m.A s
    let J := radialOriginMixedRmCoeff m.A s
    let Q := radialOriginQuotient m.A s
    let v := deriv m.V s
    let H := 2 * m.A s * radialProfileSlope m.A s * v
    L + 2 * K / P = H ∧ (2 * J + Q * L) / P =
      4 * deriv (deriv m.V) s + 2 * v * radialOriginConnectionCoeff m.A s := by
  let s := r ^ 2
  let L := radialOriginRadialRmCoeff m.A s
  let P := m.A s ^ 2
  let K := radialOriginTangentialRmCoeff m.A s
  let C := radialProfileSlope m.A s
  let v := deriv m.V s
  let H := 2 * m.A s * C * v
  obtain ⟨hR, hH⟩ := m.radial_algebra hr
  change 3 * L = P * (2 * v + 4 * s * deriv (deriv m.V) s) at hR
  change s * L + 2 * (1 - C ^ 2) = s * H at hH
  have hs : s ≠ 0 := pow_ne_zero 2 hr.ne'
  have hP : P ≠ 0 := pow_ne_zero 2 (m.positiveA _).ne'
  have hQ := mul_radialOriginQuotient m.unitA s
  have hJ := mul_radialOriginMixedRmCoeff m.smoothA m.unitA s
  have hC := mul_radialOriginConnectionCoeff m.unitA s
  have hK : s * K = P * (1 - C ^ 2) := by
    have h := mul_radialOriginQuotient (A := radialProfileSlope m.A)
      (by simp [radialProfileSlope, m.unitA]) s
    change s * (P * _) = _
    rw [mul_left_comm, h]
  have htan : L * P + 2 * K = H * P := by
    apply mul_left_cancel₀ hs
    linear_combination P * hH + 2 * hK
  constructor
  · change L + 2 * K / P = H
    field_simp [hP]
    linarith only [htan]
  · change (2 * _ + _ * L) / P = 4 * _ + 2 * v * _
    rw [div_eq_iff hP]
    apply mul_left_cancel₀ hs
    change s * radialOriginQuotient m.A s = 1 - P at hQ
    change s * radialOriginMixedRmCoeff m.A s = L - K at hJ
    change s * radialOriginConnectionCoeff m.A s = 1 - m.A s * C at hC
    dsimp only [H] at htan
    linear_combination 2 * hJ + L * hQ - htan + hR - (2 * v * P) * hC

local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The classical radial equations imply the full covariant steady equation with paper sign. -/
theorem steady : gradientRicciSoliton m.metric (-m.potential) 0 := by
  intro x u v
  change ricciTensor m.metric x u v +
    hessFun m.metric (fun y => (-m.V) (‖y‖ ^ 2)) x u v = 0 / 2 * _
  rw [zero_div, zero_mul]
  change Euc 4 at u v
  rw [metric, radialOriginMetric_hessFun m.A (-m.V) m.smoothA m.smoothV.neg m.unitA _ x u v]
  have hdV : deriv (-m.V) = -deriv m.V := funext fun _ => deriv.neg
  have hddV : deriv (-deriv m.V) = -deriv (deriv m.V) := funext fun _ => deriv.neg
  rw [hdV, hddV]
  by_cases hx : x = 0
  · subst x
    rw [radialOriginMetric_ricci_zero]
    norm_num [m.warp_first_tip, radialProfileSlope, m.unitA, Pi.neg_apply,
      m.radial.squared_potential_slope_tip m.smoothV (fun _ => rfl), Euc]
  · rw [radialOriginMetric_ricci]
    norm_num only [Euc, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
      show (4 : ℝ) - 2 = 2 by norm_num, Pi.neg_apply]
    obtain ⟨h₁, h₂⟩ := m.radial_coefficients (norm_pos_iff.mpr hx)
    rw [h₁, h₂]
    ring

/-- Tip scalar computed from the normalized radial equation and the curvature tensor. -/
theorem tip_scalar : metricScalarAt m.metric 0 = 1 := by
  rw [metric, radialOriginMetric_scalar_zero, m.warp_first_tip]
  norm_num [Euc]

end BryantModel
end BryantBlueprint
