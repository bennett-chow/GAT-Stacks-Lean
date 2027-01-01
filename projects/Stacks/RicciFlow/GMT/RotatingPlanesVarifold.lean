/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.Mul

/-! # Rotating planes: a stationary varifold with nonconical tangent varifolds

Source: Differential Geometry Stacks Project, geometric measure theory,
`changing-planes.html` (sections `#average`, `#stationary`, `#origin`, `#test`,
`#tangents`, `#phases`, `#theorem`).

The page builds a stationary `2`-varifold `V` in `ℝ³` whose weight is homogeneous
of degree two, but whose tangent varifolds at the origin are not unique and are not cones.
A cone would be invariant under every positive dilation. Along the magnifications `4^j` and
`2 · 4^j` the dilates of `V` are constant sequences with distinct limits `V` and `D₂#V`;
dilation by two exchanges them, so neither limit is a cone. The homogeneous weight alone does
not see this: the rotating plane distribution does. At a point
`x ≠ 0` with `r = |x|` and radial unit vector `e = x / r`, complete `e` to an
orthonormal frame `e, u, v` and rotate the last two vectors by the angle
`α(r) = (π/4) log₂ r`:
`u_α = cos α • u + sin α • v`, `v_α = -sin α • u + cos α • v`.
The varifold puts weight `1/2` on each of the planes `span(e, u_α)` and
`span(e, v_α)`, with total weight density `1/r` with respect to Lebesgue measure.

This file checks the explicit computations behind the example.

* `rot_projector_sum`, `averaged_projection`: the averaged plane projector
  `e eᵀ + ½(u_α u_αᵀ + v_α v_αᵀ)` equals `½(I + e eᵀ)`, whatever the angle `α`.
  Only `cos² α + sin² α = 1` is used.
* `weightedProj_eq`, `weightedProj_divergence_free`: the matrix field
  `G = 2A/r = I/r + x xᵀ/r³` (twice the averaged projector divided by `r`) has
  explicit coordinate partial derivatives `∂_j G_ij = x_i (1/r³ - 3 x_j²/r⁵)`,
  and its divergence `∑_j ∂_j G_ij` vanishes off the origin. This is the
  pointwise identity behind stationarity.
* `boundary_flux_tendsto`, `radial_mass`: the boundary term over the sphere of
  radius `ε` is at most `4π ε² · (1/ε) · M = 4π ε M → 0`, and the mass in the
  ball of radius `R` is `∫₀ᴿ 4π r dr = 2π R²`, i.e. density `2` at the origin.
* `test_averages`, `four_mul_planeAngle`, `planeAngle_div`, `planeAngle_div_four`,
  `fourthAverage_dilate_two`, `fourthAverage_dilate_four`, `projectors_exchange`:
  the fourth-power test `½(cos⁴ α + sin⁴ α) = 3/8 + ⅛ cos 4α` sees the angle,
  while the square test `½(cos² α + sin² α) = ½` does not. Dilating by `4`
  shifts the angle by `π/2` and exchanges the two planes, so `D₄#V = V`;
  dilating by `2` flips the sign of `cos(π log₂ r)` in the fourth-power test.
* `separation`, `phases`: near `r = 1` the fourth-power test is above `3/8` for
  `V` and below `3/8` for the dilate by `2`. For phases, the test radius matters:
  `s ↦ cos(π s)` takes the same value at `1/2` and `3/2`. For distinct phases `s, t ∈ [0, 2)`
  test at `r = 2^s`, where one value is `cos 0 = 1` and the other `cos(π(s - t)) < 1`
  (`phases`). The strict gap persists on an annulus, and a nonnegative cutoff supported there
  away from the axis and positive somewhere separates the measures; a single radius is not
  enough for that.

Not proved here: the measure-theoretic construction of `V`, the first-variation
formula `δV(X) = ∫ A : DX d‖V‖` itself, and the identification of the tangent
varifolds as limits of dilates. Those are the page's arguments; this file supplies
the calculations they rely on.
-/

namespace RicciFlow.GMT.RotatingPlanes

open Real Matrix

/-- The first rotated vector `u_α = cos α • u + sin α • v` in the plane of `u, v`. -/
noncomputable def rotU (u v : Fin 3 → ℝ) (α : ℝ) : Fin 3 → ℝ :=
  Real.cos α • u + Real.sin α • v

/-- The second rotated vector `v_α = -sin α • u + cos α • v` in the plane of `u, v`. -/
noncomputable def rotV (u v : Fin 3 → ℝ) (α : ℝ) : Fin 3 → ℝ :=
  (-Real.sin α) • u + Real.cos α • v

/-- The Euclidean norm `r = |x| = √(x₀² + x₁² + x₂²)` of a point of `ℝ³`. -/
noncomputable def rho (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ k, x k ^ 2)

/-- The entry `G_ij(x) = δ_ij / r + x_i x_j / r³` of the matrix field `G = 2A/r`,
where `A = ½(I + e eᵀ)` is the averaged plane projector and `e = x/r`
(see `weightedProj_eq`). The factor `2` only clears the `½`. -/
noncomputable def weightedProj (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (if i = j then 1 else 0) / rho x + x i * x j / rho x ^ 3

/-- The partial derivative `∂_j G_ij(x) = x_i (1/r³ - 3 x_j² / r⁵)`, valid for `x ≠ 0`
(see `weightedProj_divergence_free`). It is `x_i` times `∂_j (x_j / r³)`. -/
noncomputable def weightedProjDeriv (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  x i * (1 / rho x ^ 3 - 3 * x j ^ 2 / rho x ^ 5)

/-- The rotation angle `α(r) = (π/4) log₂ r` of the planes at radius `r`. -/
noncomputable def planeAngle (r : ℝ) : ℝ := π / 4 * Real.logb 2 r

/-- The fourth-power test `½(cos⁴ α + sin⁴ α)`. For orthonormal `u, v` it is the average of
the fourth powers of the components along `u` of `u_α` and `v_α`, namely `cos α` and
`-sin α`; that interpretation is not proved here, only the trigonometric expression. -/
noncomputable def fourthAverage (α : ℝ) : ℝ := (1 / 2) * (Real.cos α ^ 4 + Real.sin α ^ 4)

/-- The square test `½(cos² α + sin² α)`, the analogous average of squares. -/
noncomputable def squareAverage (α : ℝ) : ℝ := (1 / 2) * (Real.cos α ^ 2 + Real.sin α ^ 2)

/-- **Rotation does not change the projector onto the `u, v` plane.**
`u_α u_αᵀ + v_α v_αᵀ = u uᵀ + v vᵀ` for any vectors `u, v` and any angle `α`; the cross
terms cancel and the diagonal terms carry `cos² α + sin² α = 1`. -/
theorem rot_projector_sum (u v : Fin 3 → ℝ) (α : ℝ) :
    vecMulVec (rotU u v α) (rotU u v α) + vecMulVec (rotV u v α) (rotV u v α) =
      vecMulVec u u + vecMulVec v v := by
  ext i j
  simp only [rotU, rotV, vecMulVec_apply, Matrix.add_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (u i * u j + v i * v j) * Real.cos_sq_add_sin_sq α

/-- **The averaged projector is independent of the angle.** If `e eᵀ + u uᵀ + v vᵀ = I`
(for instance, `e, u, v` orthonormal), the average of the projectors onto
`span(e, u_α)` and `span(e, v_α)`, namely `e eᵀ + ½(u_α u_αᵀ + v_α v_αᵀ)`, equals
`½(I + e eᵀ)` for every `α`. The hypothesis replaces `u uᵀ + v vᵀ` by `I - e eᵀ`. -/
theorem averaged_projection (e u v : Fin 3 → ℝ)
    (h : vecMulVec e e + vecMulVec u u + vecMulVec v v = 1) (α : ℝ) :
    vecMulVec e e + (1 / 2 : ℝ) •
        (vecMulVec (rotU u v α) (rotU u v α) + vecMulVec (rotV u v α) (rotV u v α)) =
      (1 / 2 : ℝ) • (1 + vecMulVec e e) := by
  rw [rot_projector_sum]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linear_combination (1 / 2 : ℝ) * hij

/-- **The field `G` is twice the averaged projector divided by `r`.** With `e = x / r`,
`G_ij = 2 (½(I + e eᵀ))_ij / r`. At `x = 0` both sides are `0` by Lean's convention
`a / 0 = 0` and `0⁻¹ = 0`; for `x ≠ 0` this is `δ_ij / r + x_i x_j / r³`. -/
theorem weightedProj_eq (x : Fin 3 → ℝ) (i j : Fin 3) :
    weightedProj i j x =
      2 * ((1 / 2 : ℝ) • (1 + vecMulVec ((rho x)⁻¹ • x) ((rho x)⁻¹ • x))) i j / rho x := by
  simp only [weightedProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (rho x) 0 with h | h
  · simp [h]
  · field_simp

/-- A coordinate of a point moving on a line: `t ↦ (x + t • s)_k` has derivative `s_k`. -/
theorem hasDerivAt_coord (x s : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • s) k) (s k) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s k)).const_add (x k)

/-- The squared norm along a line: `t ↦ |x + t • s|²` has derivative `∑_k 2 x_k s_k` at `0`. -/
theorem hasDerivAt_normSq_line (x s : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ k, (x + t • s) k ^ 2) (∑ k, 2 * x k * s k) 0 :=
  HasDerivAt.fun_sum fun k _ => by simpa using (hasDerivAt_coord x s k).fun_pow 2

/-- The radius along a line: for `x ≠ 0`, `t ↦ |x + t • s|` has derivative
`(∑_k x_k s_k) / |x|` at `t = 0`. The square `|x + t • s|²` has derivative `2 ∑_k x_k s_k`,
and `|x| > 0` because some coordinate of `x` is nonzero. -/
theorem hasDerivAt_rho_line (x s : Fin 3 → ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => rho (x + t • s)) ((∑ k, x k * s k) / rho x) 0 := by
  have hS : 0 < ∑ k, x k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
      ⟨k, Finset.mem_univ k, by simpa using pow_pos (abs_pos.mpr hk) 2⟩
  have h0 : ∑ k, (x + (0 : ℝ) • s) k ^ 2 ≠ 0 := by simpa using hS.ne'
  have h := (hasDerivAt_normSq_line x s).sqrt h0
  have hv : (∑ k, 2 * x k * s k) / (2 * √(∑ k, (x + (0 : ℝ) • s) k ^ 2)) =
      (∑ k, x k * s k) / rho x := by
    simp_rw [zero_smul, add_zero, mul_assoc, ← Finset.mul_sum, rho]
    exact mul_div_mul_left _ _ two_ne_zero
  rw [hv] at h
  exact h

/-- The radius along a coordinate line: for `x ≠ 0`, `t ↦ |x + t e_j|` has derivative
`x_j / |x|` at `t = 0` (`hasDerivAt_rho_line` with `s = e_j`). -/
theorem hasDerivAt_rho (x : Fin 3 → ℝ) (hx : x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => rho (x + t • Pi.single j (1 : ℝ))) (x j / rho x) 0 := by
  have h := hasDerivAt_rho_line x (Pi.single j (1 : ℝ)) hx
  have hsum : ∑ k, x k * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = x j := by
    simp [Pi.single_apply]
  rwa [hsum] at h

/-- **Stationarity, pointwise.** For `x ≠ 0` and each `i, j`, the entry `G_ij` of
`G = I/r + x xᵀ/r³` has partial derivative `∂_j G_ij = x_i (1/r³ - 3 x_j²/r⁵)` along the
coordinate line through `x` in direction `e_j`, and the divergence `∑_j ∂_j G_ij` is `0`.
The `δ_ij` contributions `-δ_ij x_j/r³` (from `1/r`) and `+δ_ij x_j/r³` (from `x_i x_j`)
cancel; the sum is `x_i (3/r³ - 3 r²/r⁵) = 0`, using `∑_j x_j² = r²`. -/
theorem weightedProj_divergence_free (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    (∀ i j : Fin 3, HasDerivAt (fun t : ℝ => weightedProj i j (x + t • Pi.single j (1 : ℝ)))
      (weightedProjDeriv i j x) 0) ∧ ∀ i : Fin 3, ∑ j, weightedProjDeriv i j x = 0 := by
  have hS : 0 < ∑ k, x k ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
      ⟨k, Finset.mem_univ k, by simpa using pow_pos (abs_pos.mpr hk) 2⟩
  have hρ : 0 < rho x := Real.sqrt_pos.mpr hS
  have hρ2 : rho x ^ 2 = ∑ k, x k ^ 2 := Real.sq_sqrt hS.le
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have hr := hasDerivAt_rho x hx j
    have hr0 : rho (x + (0 : ℝ) • Pi.single j (1 : ℝ)) ≠ 0 := by simpa using hρ.ne'
    have h1 := (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℝ) else 0)).fun_div hr hr0
    have h2 := ((hasDerivAt_coord x (Pi.single j (1 : ℝ)) i).fun_mul
      (hasDerivAt_coord x (Pi.single j (1 : ℝ)) j)).fun_div (hr.fun_pow 3) (pow_ne_zero 3 hr0)
    refine (show HasDerivAt (fun t : ℝ => weightedProj i j (x + t • Pi.single j (1 : ℝ))) _ 0
      from h1.fun_add h2).congr_deriv ?_
    simp only [weightedProjDeriv, zero_smul, add_zero, Pi.single_eq_same, Pi.single_apply]
    norm_num
    split_ifs with hij
    · subst hij
      field_simp
      ring
    · field_simp
      ring
  · simp only [weightedProjDeriv, Fin.sum_univ_three] at hρ2 ⊢
    have e : x i * (1 / rho x ^ 3 - 3 * x 0 ^ 2 / rho x ^ 5) +
        x i * (1 / rho x ^ 3 - 3 * x 1 ^ 2 / rho x ^ 5) +
        x i * (1 / rho x ^ 3 - 3 * x 2 ^ 2 / rho x ^ 5) =
        x i * (3 / rho x ^ 3 - 3 * rho x ^ 2 / rho x ^ 5) := by
      rw [hρ2]
      ring
    rw [e]
    field_simp
    ring

/-- **The boundary term vanishes.** On the sphere of radius `ε` (area `4π ε²`) the weight
density is `1/ε`; if the integrand is bounded by `M`, the boundary contribution is at most
`(4π ε²)(1/ε) M = 4π ε M`, which tends to `0` as `ε → 0⁺`. -/
theorem boundary_flux_tendsto (M : ℝ) :
    (∀ ε : ℝ, 0 < ε → (4 * π * ε ^ 2) * (1 / ε) * M = 4 * π * ε * M) ∧
      Filter.Tendsto (fun ε : ℝ => 4 * π * ε * M) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · field_simp
  · have hc : Continuous (fun ε : ℝ => 4 * π * ε * M) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Mass and density at the origin.** With weight density `1/r`, the mass in the ball of
radius `R` is `∫₀ᴿ (4π r²)(1/r) dr = ∫₀ᴿ 4π r dr = 2π R²`; divided by the area `π R²` of the
flat disk this gives the ratio `2πR² / (πR²) = 2`, independent of `R`: the weight is
homogeneous of degree two. -/
theorem radial_mass (R : ℝ) :
    ∫ r in (0 : ℝ)..R, 4 * π * r = 2 * π * R ^ 2 ∧
      (R ≠ 0 → (∫ r in (0 : ℝ)..R, 4 * π * r) / (π * R ^ 2) = 2) := by
  have h : ∫ r in (0 : ℝ)..R, 4 * π * r = 2 * π * R ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  refine ⟨h, fun hR => ?_⟩
  rw [h]
  have := Real.pi_pos.ne'
  field_simp

/-- **The fourth-power test sees the angle; the square test does not.**
`½(cos⁴ α + sin⁴ α) = 3/8 + ⅛ cos 4α` (from `cos 4α = 2(2cos² α - 1)² - 1`), while
`½(cos² α + sin² α) = ½` for every `α`. -/
theorem test_averages (α : ℝ) :
    fourthAverage α = 3 / 8 + 1 / 8 * Real.cos (4 * α) ∧ squareAverage α = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · have h4 : Real.cos (4 * α) = 2 * (2 * Real.cos α ^ 2 - 1) ^ 2 - 1 := by
      rw [show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul, Real.cos_two_mul]
    rw [fourthAverage, h4]
    linear_combination (1 / 2 : ℝ) * (Real.sin α ^ 2 + 1 - Real.cos α ^ 2) *
      Real.sin_sq_add_cos_sq α
  · rw [squareAverage, Real.cos_sq_add_sin_sq]
    norm_num

/-- The phase of the fourth-power test: `4 α(r) = π log₂ r`. -/
theorem four_mul_planeAngle (r : ℝ) : 4 * planeAngle r = π * Real.logb 2 r := by
  rw [planeAngle]
  ring

/-- **Dilation shifts the angle.** For `r, c ≠ 0`, `α(r/c) = α(r) - (π/4) log₂ c`. -/
theorem planeAngle_div (r c : ℝ) (hr : r ≠ 0) (hc : c ≠ 0) :
    planeAngle (r / c) = planeAngle r - π / 4 * Real.logb 2 c := by
  rw [planeAngle, planeAngle, Real.logb_div hr hc]
  ring

/-- Dilation by `4` shifts the angle by `π/2`: `α(r/4) = α(r) - π/2`, as `log₂ 4 = 2`. -/
theorem planeAngle_div_four (r : ℝ) (hr : r ≠ 0) :
    planeAngle (r / 4) = planeAngle r - π / 2 := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [planeAngle_div r 4 hr (by norm_num), h4]
  ring

/-- **Dilation by `2` flips the fourth-power test.** For `r ≠ 0`,
`cos(π log₂(r/2)) = -cos(π log₂ r)` (as `log₂(r/2) = log₂ r - 1`), so the test at `r/2`
is `3/8 - ⅛ cos(π log₂ r)`. -/
theorem fourthAverage_dilate_two (r : ℝ) (hr : r ≠ 0) :
    Real.cos (π * Real.logb 2 (r / 2)) = -Real.cos (π * Real.logb 2 r) ∧
      fourthAverage (planeAngle (r / 2)) = 3 / 8 - 1 / 8 * Real.cos (π * Real.logb 2 r) := by
  have h1 : Real.cos (π * Real.logb 2 (r / 2)) = -Real.cos (π * Real.logb 2 r) := by
    rw [Real.logb_div hr two_ne_zero, Real.logb_self_eq_one one_lt_two, mul_sub, mul_one,
      Real.cos_sub_pi]
  refine ⟨h1, ?_⟩
  rw [(test_averages _).1, four_mul_planeAngle, h1]
  ring

/-- **Dilation by `4` preserves the fourth-power test**: `α(r/4) = α(r) - π/2` and
`cos(4α - 2π) = cos 4α`. -/
theorem fourthAverage_dilate_four (r : ℝ) (hr : r ≠ 0) :
    fourthAverage (planeAngle (r / 4)) = fourthAverage (planeAngle r) := by
  rw [(test_averages _).1, (test_averages _).1, planeAngle_div_four r hr, mul_sub,
    show 4 * (π / 2) = 2 * π by ring, Real.cos_sub_two_pi]

/-- **A quarter turn exchanges the two planes.** At angle `α - π/2` the rotated pair is
`(u_{α-π/2}, v_{α-π/2}) = (-v_α, u_α)`, so the two rank-one projectors are exchanged.
With `planeAngle_div_four` this is the reason `D₄#V = V`. -/
theorem projectors_exchange (u v : Fin 3 → ℝ) (α : ℝ) :
    vecMulVec (rotU u v (α - π / 2)) (rotU u v (α - π / 2)) =
        vecMulVec (rotV u v α) (rotV u v α) ∧
      vecMulVec (rotV u v (α - π / 2)) (rotV u v (α - π / 2)) =
        vecMulVec (rotU u v α) (rotU u v α) := by
  have hU : rotU u v (α - π / 2) = -rotV u v α := by
    ext k
    simp only [rotU, rotV, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hV : rotV u v (α - π / 2) = rotU u v α := by
    ext k
    simp only [rotU, rotV, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hU, hV, neg_vecMulVec, vecMulVec_neg, neg_neg]
  exact ⟨rfl, rfl⟩

/-- **Separation near `r = 1`.** If `r ≠ 0` and `|log₂ r| < 1/4`, then
`π |log₂ r| < π/4 < π/2`, so `cos(π log₂ r) > 0`; the fourth-power test is above `3/8`
at `r` and below `3/8` at `r/2`. Hence the dilate by `2` differs from `V`. -/
theorem separation (r : ℝ) (hr : r ≠ 0) (h : |Real.logb 2 r| < 1 / 4) :
    fourthAverage (planeAngle (r / 2)) < 3 / 8 ∧ 3 / 8 < fourthAverage (planeAngle r) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos (π * Real.logb 2 r) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith
  rw [(fourthAverage_dilate_two r hr).2, (test_averages _).1, four_mul_planeAngle]
  constructor <;> linarith

/-- **Distinct phases give distinct tangent data.** For `s ≠ t` in `[0, 2)`,
`cos(π (s - t)) < 1`: `cos x = 1` forces `x = 2π n`, and `|s - t| < 2` forces `n = 0`. This is
the comparison at the test radius `r = 2^s`, where the phase-`s` value is `cos 0 = 1`; at a
fixed radius `cos(π s)` alone would not separate `s = 1/2` from `s = 3/2`. -/
theorem phases (s t : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 2) (ht : t ∈ Set.Ico (0 : ℝ) 2)
    (hst : s ≠ t) : Real.cos (π * (s - t)) < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one _) fun heq => hst ?_
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp heq
  have h2 : (n : ℝ) * 2 = s - t := by
    apply mul_left_cancel₀ Real.pi_pos.ne'
    linear_combination hn
  have hlt : (n : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
  have hgt : (-1 : ℝ) < n := by linarith [hs.1, hs.2, ht.1, ht.2]
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hlt
    have : -1 < n := by exact_mod_cast hgt
    omega
  subst hn0
  simp at h2
  linarith

end RicciFlow.GMT.RotatingPlanes
