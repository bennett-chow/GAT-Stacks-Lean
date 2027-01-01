/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ConformalProfile

/-! # The model chart in potential-radius coordinates

The Cartesian polar change preserves directions and replaces radii by the inverse of
the radial potential. Its differential has eigenvalue `r′(s)` on the radial line and
`r(s)/s` on the tangent space of the sphere of radius `s`.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial change preserving the normal-coordinate direction. -/
def changeRadius (u : ℝ → ℝ) (x : E) : E := (u ‖x‖ / ‖x‖) • x

/-- A positive-radius change takes the prescribed norm. -/
theorem norm_changeRadius {u : ℝ → ℝ} {x : E} (hx : 0 < ‖x‖) (hu : 0 < u ‖x‖) :
    ‖changeRadius u x‖ = u ‖x‖ := by
  rw [changeRadius, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hu hx),
    div_mul_cancel₀ _ hx.ne']

private theorem smooth_changeRadius {u : ℝ → ℝ} {x : E} (hx : 0 < ‖x‖)
    (hu : ContDiffAt ℝ ∞ u ‖x‖) : ContDiffAt ℝ ∞ (changeRadius u) x := by
  have hn := contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hx)
  exact ((hu.comp x hn).div hn hx.ne').smul contDiffAt_id

private theorem changeRadius_cancel {u v : ℝ → ℝ} {x : E} (hx : 0 < ‖x‖)
    (hu : 0 < u ‖x‖) (he : v (u ‖x‖) = ‖x‖) : changeRadius v (changeRadius u x) = x := by
  rw [changeRadius, norm_changeRadius hx hu, he, changeRadius, smul_smul,
    div_mul_div_cancel₀ hu.ne', div_self hx.ne', one_smul]

/-- Explicit partial diffeomorphism from the punctured potential-coordinate space into
the punctured geodesic normal-coordinate space. -/
def RadialModel.polarChart {b f : ℝ → ℝ} (h : RadialModel b f) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toFun := changeRadius (RadialModel.inverseRadius f)
  invFun := changeRadius f
  source := {x | 0 < ‖x‖}
  target := {x | x ≠ 0}
  map_source' := fun x hx => norm_pos_iff.mp (by
    have hp : 0 < RadialModel.inverseRadius f ‖x‖ := h.potential_onto.mapsTo_invFunOn hx
    rw [norm_changeRadius hx hp]; exact hp)
  map_target' := fun x hx => by
    have hp := h.potential_pos (norm_pos_iff.mpr hx)
    change 0 < ‖changeRadius f x‖
    rwa [norm_changeRadius (norm_pos_iff.mpr hx) hp]
  left_inv' := fun x hx => changeRadius_cancel hx (h.potential_onto.mapsTo_invFunOn hx)
    (h.potential_onto.rightInvOn_invFunOn hx)
  right_inv' := fun x hx => changeRadius_cancel (norm_pos_iff.mpr hx)
    (h.potential_pos (norm_pos_iff.mpr hx)) (h.inverseRadius_potential (norm_pos_iff.mpr hx))
  open_source := isOpen_lt continuous_const continuous_norm
  open_target := isOpen_ne_fun continuous_id continuous_const
  contMDiffOn_toFun := fun x hx =>
    (smooth_changeRadius hx (h.smooth_inverseRadius.contDiffAt
      (Ioi_mem_nhds hx))).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := fun x hx => (smooth_changeRadius (norm_pos_iff.mpr hx)
    h.smooth_potential.contDiffAt).contMDiffAt.contMDiffWithinAt

/-- Differential of the Euclidean norm in radial inner-product form. -/
theorem hasFDerivAt_norm_of_pos {x : E} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hx.ne')
  convert hh using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext v
    simp only [smul_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg x)]
    field_simp
    simp [mul_comm]

/-- Differential of a smooth radial change away from its origin. -/
theorem differential_changeRadius {u : ℝ → ℝ} {x : E} (hx : 0 < ‖x‖) {d : ℝ}
    (hd : HasDerivAt u d ‖x‖) (v : E) :
    fderiv ℝ (changeRadius u) x v =
      (u ‖x‖ / ‖x‖) • v + (((d - u ‖x‖ / ‖x‖) / ‖x‖ ^ 2) * ⟪x, v⟫_ℝ) • x := by
  have hquot := hd.div (hasDerivAt_id ‖x‖) hx.ne'
  have hdNorm := hasFDerivAt_norm_of_pos hx
  have hh := ((hquot.comp_hasFDerivAt x hdNorm).smul (hasFDerivAt_id x)).fderiv
  change fderiv ℝ (changeRadius u) x = _ at hh
  rw [hh]
  simp only [Function.comp_apply, Pi.div_apply, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    innerSL_apply_apply, mul_one]
  congr 2
  field_simp

/-- Angular and radial coefficients after pulling the normal-coordinate Gram form back by a
radial change. The positive target radius makes the calculation independent of the tip. -/
theorem radial_gram_changeRadius {A u : ℝ → ℝ} (hA0 : A 0 = 1) {x : E} (hx : 0 < ‖x‖)
    (hu : 0 < u ‖x‖) {d : ℝ} (hd : HasDerivAt u d ‖x‖) (v w : E) :
    radialOriginBilinearField A (changeRadius u x)
      (fderiv ℝ (changeRadius u) x v) (fderiv ℝ (changeRadius u) x w) =
    let s := ‖x‖
    let r := u s
    let n := s⁻¹ • x
    let rs := ⟪n, v⟫_ℝ * ⟪n, w⟫_ℝ
    d ^ 2 * rs + (r * A (r ^ 2) / s) ^ 2 * (⟪v, w⟫_ℝ - rs) := by
  let s := ‖x‖
  let r := u s
  let a := r / s
  let e := (d - a) / s ^ 2
  let V := fun v : E => a • v + (e * ⟪x, v⟫_ℝ) • x
  have hD (v : E) : fderiv ℝ (changeRadius u) x v = V v := differential_changeRadius hx hd v
  have hnorm := norm_changeRadius hx hu
  have horth (v : E) : ⟪changeRadius u x, V v⟫_ℝ = a * d * ⟪x, v⟫_ℝ := by
    change ⟪a • x, a • v + (e * ⟪x, v⟫_ℝ) • x⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    change a * (a * _) + a * (e * _ * s ^ 2) = _
    dsimp [e]
    field_simp [show s ≠ 0 from hx.ne']
    ring
  have hinner : ⟪V v, V w⟫_ℝ = a ^ 2 * ⟪v, w⟫_ℝ +
      ((d ^ 2 - a ^ 2) / s ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
    simp only [V, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v x]
    dsimp [e]
    change _ = _ + ((d ^ 2 - a ^ 2) / ‖x‖ ^ 2) * _ * _
    field_simp [show s ≠ 0 from hx.ne', hx.ne']
    ring
  rw [radialOriginBilinearField_apply, hnorm, hD, hD, horth, horth, hinner]
  simp only [real_inner_smul_left]
  have hQ : r ^ 2 * radialOriginQuotient A (r ^ 2) = 1 - A (r ^ 2) ^ 2 :=
    mul_radialOriginQuotient hA0 _
  change A (r ^ 2) ^ 2 * (a ^ 2 * ⟪v, w⟫_ℝ + (d ^ 2 - a ^ 2) / s ^ 2 * _ * _) +
    radialOriginQuotient A (r ^ 2) * (a * d * _) * (a * d * _) = _
  dsimp only [a]
  field_simp [show s ≠ 0 from hx.ne', hx.ne']
  linear_combination s ^ 6 * d ^ 2 * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ * hQ

end BryantBlueprint
