import Mathlib.Tactic

/-! The two scalar barriers and the strict ordering of the Sturm potentials. All
inequalities are pointwise real arithmetic, including at the split point x=2/5. -/

namespace TwoRadius

/-- The horizontal-radius barrier in §5. -/
noncomputable def barrier (x : ℝ) : ℝ := 4 + 4/3 * (1-x) + 8/15 * (1-x)^2

/-- The numerator of the potential difference, after multiplication by D. -/
noncomputable def potentialGap (D x u z : ℝ) : ℝ :=
  3/2 * D - 8 + 6*x + u^2/x + 2*u*z + 3*x*z^2 - 4*u - 2*x*z

theorem potentialGap_pos {D x u z : ℝ} (hx : 0 < x) (hx₁ : x < 1) (hu : 0 ≤ u)
    (hud : u ≤ 1-x) (hD : barrier x < D) : 0 < potentialGap D x u z := by
  let B := 3/2 * D - 8 + 17/3*x + 2*u^2/(3*x) - 10/3*u
  have hsq : potentialGap D x u z - B = (3*x*z+u-x)^2/(3*x) := by
    unfold potentialGap B
    field_simp
    ring
  have hB : B ≤ potentialGap D x u z := by
    have := div_nonneg (sq_nonneg (3*x*z+u-x)) (show 0 ≤ 3*x by linarith)
    linarith
  have hD' := hD
  unfold barrier at hD'
  by_cases hs : x ≤ 2/5
  · have hsq₂ : B - (3/2*(D+x)-8) = (2*u-5*x)^2/(6*x) := by
      unfold B
      field_simp
      ring
    have hn := div_nonneg (sq_nonneg (2*u-5*x)) (show 0 ≤ 6*x by linarith)
    have hlow := mul_nonneg (show 0 ≤ 1-x-3/5 by linarith) (show 0 ≤ 1-x+3/5 by linarith)
    nlinarith
  · let v := u/x
    have huv : v*x = u := div_mul_cancel₀ _ hx.ne'
    have hv : 0 ≤ v := div_nonneg hu hx.le
    have hv' : v ≤ 3/2 := (div_le_iff₀ hx).2 (by linarith)
    have hp := mul_nonneg (show 0 ≤ 3/2-v by linarith) (show 0 ≤ 7-2*v by linarith)
    have hpoly : 0 < 11+2*v^2-10*v := by nlinarith
    have hDlow : 4+4/3*(1-x) < D := by nlinarith [sq_nonneg (1-x)]
    have he : B = 3/2*D-8 + x*(17+2*v^2-10*v)/3 := by
      unfold B
      rw [← huv]
      field_simp
      ring
    nlinarith [mul_pos hx hpoly]

/-- Exact value of (L+1)(D-H(x)) in orbit variables, from the equations
for D and x and the product rule for the radial Laplacian. -/
noncomputable def barrierSource (D x u a' : ℝ) : ℝ :=
  4*((1-x)+a'^2) - 4/3*((1-x)+(8*x*(1-x)-4*u^2)/D) -
    8/15*((1-x)^2 + (16*x*(1-x)^2 + 8*(2*x-1)*u^2)/D)

theorem barrierSource_pos {D x u a' : ℝ} (hD : 4 < D) (hx : 0 < x)
    (hx₁ : x < 1) (hu : 0 < u) : 0 < barrierSource D x u a' := by
  have hD₀ : 0 < D := by linarith
  let d := 1-x
  have hd : 0 < d := sub_pos.mpr hx₁
  have eqn : D * barrierSource D x u a' =
      4*D*a'^2 + 16/15*u^2 +
      8/3*x*d*(D-4) + 8/15*d^2*(4*D-16*x) + 128/15*d*u^2 := by
    unfold barrierSource d
    field_simp
    ring
  have h1 := mul_nonneg (mul_nonneg hx.le hd.le) (sub_nonneg.mpr hD.le)
  have h2 := mul_nonneg (sq_nonneg d) (show 0 ≤ 4*D-16*x by linarith)
  have h3 := mul_nonneg hd.le (sq_nonneg u)
  have h4 := mul_nonneg hD₀.le (sq_nonneg a')
  have hu₂ := sq_pos_of_pos hu
  exact pos_of_mul_pos_right (by nlinarith only [eqn,h1,h2,h3,h4,hu₂]) hD₀.le

/-- At a down-crossing of z through zero, its first-order equation supplies
a strictly positive initial value for the barrier D-H. -/
theorem barrier_at_crossing {D x b z' : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hx' : x < 1/3)
    (hz' : z' ≤ 0) (he : b*z' = 4-2*x-D/2) : barrier x < D := by
  have h := mul_nonpos_of_nonneg_of_nonpos hb.le hz'
  unfold barrier
  nlinarith [mul_nonneg hx (show 0 ≤ 1-x by linarith)]

end TwoRadius
