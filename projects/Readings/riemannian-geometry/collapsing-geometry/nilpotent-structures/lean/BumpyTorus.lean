/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Round

/-! # The curvature of the bumpy torus

Source: Differential Geometry Stacks Project, *Riemannian geometry → Collapsing geometry →
Nilpotent structures → A bumpy torus* (`bumpy-torus.html`, sections `#metric`, `#curvature`,
`#peaks`, `#size`).

On the plane with coordinates `(x, y)` put
* `c = 1 / (128 π²)` (`bumpConst`),
* `S(x, y) = cos 2πx + cos 2πy` (`cosSum`), a `ℤ²`-periodic function with `|S| ≤ 2`,
* `φ = c δ² S` (`bumpPotential`), and the conformal metric `q = δ² e^{2φ} (dx² + dy²)`.

For a conformal metric `e^{2f} (dx² + dy²)` the Gauss curvature is `K = -e^{-2f} Δf`, with the
sign convention that the round sphere has `K > 0` (the site's `conformal_plane_curvature`).
Here `f = log δ + φ`, so `K = -δ⁻² e^{-2φ} (∂²ₓφ + ∂²ᵧφ)`; we take this expression as the
definition `curvature` (built from the two one-variable second derivatives), and prove:

* `laplacian_potential`: `∂²ₓφ + ∂²ᵧφ = -4π² c δ² S`;
* `curvature_eq`: `K = e^{-2φ} S / 32` for `δ ≠ 0`, because `4π² c = 1/32`;
* `abs_curvature_le`, `abs_curvature_lt`: for `0 < δ ≤ 1`, `|K| ≤ e^{4c}/16 < 1/8`;
* `strictMonoOn_mul_exp`, `curvature_le_origin`, `curvature_eq_origin_iff`, `curvature_origin`:
  `K` is a strictly increasing function of `S` on `[-2, 2]`, so its maximum value
  `e^{-4cδ²}/16` is attained exactly on the integer lattice `ℤ²` (the curvature peaks);
* `exists_int_dist_le`, `lengthScale_le`, `chart_radius_lt`: the arithmetic behind the
  statement that every chart of radius `2δ` is global: each point lies within Euclidean
  distance `1/√2` of `ℤ²`, the conformal length factor `δ e^{φ}` is at most `e^{2c} δ`, and
  `(e^{2c} δ/√2 + b/2) e^{1/8} < 2δ` when `b ≤ δ/2`.

Not proved here: that the displayed expression is the Gauss curvature of `q` (that is the
site's `conformal_plane_curvature`), the invariance of the central form (the site's
`invariant_form`), the Riemannian diameter bound `diam(T², q) ≤ e^{2c} δ/√2` (which follows
from the two pointwise facts above by integrating along straight segments), and the
statement that a product with a line has scalar curvature `2K`.
-/

namespace RicciFlow.Geometry.BumpyTorus

open Real

/-- The amplitude constant `c = 1 / (128 π²)` of the bump. It is chosen so that
`4π² c = 1/32` (`four_pi_sq_mul_bumpConst`). -/
noncomputable def bumpConst : ℝ := 1 / (128 * π ^ 2)

/-- The `ℤ²`-periodic function `S(x, y) = cos 2πx + cos 2πy`. It satisfies `|S| ≤ 2`
(`abs_cosSum_le`), and `S = 2` exactly on `ℤ²` (each cosine must equal one, see
`cos_two_pi_mul_eq_one_iff`; this step is used inside `curvature_eq_origin_iff`). -/
noncomputable def cosSum (x y : ℝ) : ℝ := Real.cos (2 * π * x) + Real.cos (2 * π * y)

/-- The conformal potential `φ = c δ² S` of the bumpy metric `q = δ² e^{2φ} (dx² + dy²)`.
Here `δ` is the scale of the torus. -/
noncomputable def bumpPotential (δ x y : ℝ) : ℝ := bumpConst * δ ^ 2 * cosSum x y

/-- The Gauss curvature of `q = δ² e^{2φ} (dx² + dy²)` given by the conformal formula
`K = -e^{-2f} Δf` with `f = log δ + φ`:
`K = -δ⁻² e^{-2φ} (∂²ₓφ + ∂²ᵧφ)`. The two second derivatives are one-variable derivatives
(`deriv` of `deriv`) of `φ` in `x` with `y` fixed, and in `y` with `x` fixed. That this is the
curvature of `q` is the site's `conformal_plane_curvature` (not proved here). -/
noncomputable def curvature (δ x y : ℝ) : ℝ :=
  -(δ ^ 2)⁻¹ * Real.exp (-2 * bumpPotential δ x y) *
    (deriv (deriv fun s => bumpPotential δ s y) x + deriv (deriv fun t => bumpPotential δ x t) y)

/-- The scalar curvature `2K` of the product of `(ℝ², q)` with a line: a line is flat and adds
no curvature, and the scalar curvature of a surface is twice its Gauss curvature (standard;
not proved here). -/
noncomputable def productScalarCurvature (δ x y : ℝ) : ℝ := 2 * curvature δ x y

/-- `4π² c = 1/32`: the normalization that makes `K = e^{-2φ} S / 32`. -/
theorem four_pi_sq_mul_bumpConst : 4 * π ^ 2 * bumpConst = 1 / 32 := by
  have := Real.pi_pos
  unfold bumpConst
  field_simp
  ring

/-- The amplitude constant is positive. -/
theorem bumpConst_pos : 0 < bumpConst := by
  unfold bumpConst
  positivity

/-- A crude numerical bound `c < 1/500`, from `π ≥ 2`, so `128 π² ≥ 512`. -/
theorem bumpConst_lt : bumpConst < 1 / 500 := by
  unfold bumpConst
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.two_le_pi]

/-- `|S| ≤ 2`, since each cosine has absolute value at most one. -/
theorem abs_cosSum_le (x y : ℝ) : |cosSum x y| ≤ 2 := by
  unfold cosSum
  have h1 := Real.abs_cos_le_one (2 * π * x)
  have h2 := Real.abs_cos_le_one (2 * π * y)
  have := abs_add_le (Real.cos (2 * π * x)) (Real.cos (2 * π * y))
  linarith

/-- `S(0, 0) = 2`. -/
theorem cosSum_zero : cosSum 0 0 = 2 := by
  simp [cosSum]
  norm_num

/-- `cos 2πx = 1` exactly when `x` is an integer. -/
theorem cos_two_pi_mul_eq_one_iff (x : ℝ) : Real.cos (2 * π * x) = 1 ↔ ∃ m : ℤ, x = m := by
  have h2 : 2 * π ≠ 0 := by positivity
  rw [Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ h2 (by rw [← hn]; ring)⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; ring⟩

/-- First derivative in `x`: `∂ₓφ = -2π c δ² sin 2πx`. -/
theorem hasDerivAt_potential_x (δ x y : ℝ) :
    HasDerivAt (fun s => bumpPotential δ s y)
      (-(2 * π * bumpConst * δ ^ 2 * Real.sin (2 * π * x))) x := by
  change HasDerivAt (fun s => bumpConst * δ ^ 2 * (Real.cos (2 * π * s) + Real.cos (2 * π * y)))
    _ x
  have h := ((hasDerivAt_id' x).const_mul (2 * π)).cos
  convert (h.add_const (Real.cos (2 * π * y))).const_mul (bumpConst * δ ^ 2) using 1
  ring

/-- Second derivative in `x`: the derivative of `-2π c δ² sin 2πs` is `-4π² c δ² cos 2πx`. -/
theorem hasDerivAt_deriv_potential_x (δ x y : ℝ) :
    HasDerivAt (deriv fun s => bumpPotential δ s y)
      (-(4 * π ^ 2 * bumpConst * δ ^ 2 * Real.cos (2 * π * x))) x := by
  have hd : (deriv fun s => bumpPotential δ s y) =
      fun s => -(2 * π * bumpConst * δ ^ 2 * Real.sin (2 * π * s)) :=
    funext fun s => (hasDerivAt_potential_x δ s y).deriv
  rw [hd]
  have h := ((hasDerivAt_id' x).const_mul (2 * π)).sin
  convert (h.const_mul (2 * π * bumpConst * δ ^ 2)).neg using 1
  ring

private theorem second_deriv_potential_x (δ x y : ℝ) :
    deriv (deriv fun s => bumpPotential δ s y) x =
      -(4 * π ^ 2 * bumpConst * δ ^ 2 * Real.cos (2 * π * x)) :=
  (hasDerivAt_deriv_potential_x δ x y).deriv

/-- The potential is symmetric in `x` and `y`, so the `y`-derivatives follow from the
`x`-derivatives. -/
private theorem potential_swap (δ x : ℝ) :
    (fun t => bumpPotential δ x t) = fun t => bumpPotential δ t x := by
  funext t
  simp only [bumpPotential, cosSum, add_comm]

/-- **Laplacian of the potential.** `∂²ₓφ + ∂²ᵧφ = -4π² c δ² S`: each cosine is an
eigenfunction, `(cos 2πx)'' = -4π² cos 2πx`. -/
theorem laplacian_potential (δ x y : ℝ) :
    deriv (deriv fun s => bumpPotential δ s y) x + deriv (deriv fun t => bumpPotential δ x t) y =
      -(4 * π ^ 2 * bumpConst * δ ^ 2 * cosSum x y) := by
  rw [second_deriv_potential_x, potential_swap, second_deriv_potential_x, cosSum]
  ring

/-- **Curvature formula.** For `δ ≠ 0`, `K = e^{-2φ} S / 32`. The factor `δ²` in `Δφ` cancels
the `δ⁻²` (this uses `δ ≠ 0`), and `4π² c = 1/32`. -/
theorem curvature_eq (δ x y : ℝ) (hδ : δ ≠ 0) :
    curvature δ x y = Real.exp (-2 * bumpPotential δ x y) * cosSum x y / 32 := by
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  unfold curvature
  rw [laplacian_potential]
  calc _ = (4 * π ^ 2 * bumpConst) * (δ ^ 2 * (δ ^ 2)⁻¹) *
        (Real.exp (-2 * bumpPotential δ x y) * cosSum x y) := by ring
    _ = _ := by rw [four_pi_sq_mul_bumpConst, mul_inv_cancel₀ hδ2]; ring

/-- `K` as a function of `S` alone: `K = k(S)/32` with `k(s) = s e^{-2cδ² s}` (for `δ ≠ 0`). -/
theorem curvature_eq_profile (δ x y : ℝ) (hδ : δ ≠ 0) :
    curvature δ x y =
      cosSum x y * Real.exp (-2 * bumpConst * δ ^ 2 * cosSum x y) / 32 := by
  rw [curvature_eq _ _ _ hδ, bumpPotential]
  have h : -2 * (bumpConst * δ ^ 2 * cosSum x y) = -2 * bumpConst * δ ^ 2 * cosSum x y := by
    ring
  rw [h]
  ring

/-- **Curvature bound.** For `0 < δ ≤ 1`, `|K| ≤ e^{4c}/16`: `|S| ≤ 2` bounds the factor `S/32`
by `1/16`, and `|φ| ≤ 2cδ² ≤ 2c` (using `δ ≤ 1`) bounds `e^{-2φ}` by `e^{4c}`. -/
theorem abs_curvature_le (δ x y : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |curvature δ x y| ≤ Real.exp (4 * bumpConst) / 16 := by
  have hc := bumpConst_pos
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hcd : 0 ≤ bumpConst * δ ^ 2 := by positivity
  have hS := abs_cosSum_le x y
  have hS2 := (abs_le.mp hS).1
  have hφ : -2 * bumpPotential δ x y ≤ 4 * bumpConst := by
    unfold bumpPotential
    nlinarith [mul_nonneg hcd (by linarith : (0 : ℝ) ≤ cosSum x y + 2),
      mul_le_mul_of_nonneg_left hδ2 hc.le]
  have hE := Real.exp_le_exp.mpr hφ
  have hm := mul_le_mul hE hS (abs_nonneg _) (Real.exp_pos _).le
  rw [curvature_eq _ _ _ hδ.ne', abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  linarith

/-- **The curvature is small.** For `0 < δ ≤ 1`, `|K| < 1/8`, because `4c < log 2`. -/
theorem abs_curvature_lt (δ x y : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |curvature δ x y| < 1 / 8 := by
  have h2 : Real.exp (4 * bumpConst) < 2 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.log_two_gt_d9, bumpConst_lt]
  linarith [abs_curvature_le δ x y hδ hδ1]

/-- **Monotone profile.** For `0 < δ ≤ 1`, `k(s) = s e^{-2cδ² s}` is strictly increasing on
`[-2, 2]`: `k'(s) = e^{-2cδ² s} (1 - 2cδ² s)`, and `2cδ² s ≤ 4cδ² < 1` there. -/
theorem strictMonoOn_mul_exp (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    StrictMonoOn (fun s => s * Real.exp (-2 * bumpConst * δ ^ 2 * s)) (Set.Icc (-2) 2) := by
  have hc := bumpConst_pos
  have hc1 := bumpConst_lt
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hcd : 0 ≤ bumpConst * δ ^ 2 := by positivity
  have hcd1 : bumpConst * δ ^ 2 ≤ bumpConst := by nlinarith
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
  intro s hs
  rw [interior_Icc] at hs
  have hd : HasDerivAt (fun s => s * Real.exp (-2 * bumpConst * δ ^ 2 * s))
      (Real.exp (-2 * bumpConst * δ ^ 2 * s) * (1 - 2 * bumpConst * δ ^ 2 * s)) s := by
    convert (hasDerivAt_id' s).mul
      (((hasDerivAt_id' s).const_mul (-2 * bumpConst * δ ^ 2)).exp) using 1
    ring
  rw [hd.deriv]
  have hpos : 0 < 1 - 2 * bumpConst * δ ^ 2 * s := by
    nlinarith [mul_nonneg hcd (by linarith [hs.2] : (0 : ℝ) ≤ 2 - s)]
  positivity

/-- **Peak value.** For `δ ≠ 0`, `K(0, 0) = e^{-4cδ²}/16`, since `S(0, 0) = 2`. -/
theorem curvature_origin (δ : ℝ) (hδ : δ ≠ 0) :
    curvature δ 0 0 = Real.exp (-4 * bumpConst * δ ^ 2) / 16 := by
  rw [curvature_eq _ _ _ hδ, bumpPotential, cosSum_zero]
  have h : -2 * (bumpConst * δ ^ 2 * 2) = -4 * bumpConst * δ ^ 2 := by ring
  rw [h]
  ring

/-- **The origin is a maximum.** For `0 < δ ≤ 1`, `K(x, y) ≤ K(0, 0)`: `K = k(S)/32` with `k`
increasing on `[-2, 2]` (`strictMonoOn_mul_exp`) and `S ≤ 2 = S(0, 0)`. -/
theorem curvature_le_origin (δ x y : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    curvature δ x y ≤ curvature δ 0 0 := by
  have hS := abs_le.mp (abs_cosSum_le x y)
  have hk := (strictMonoOn_mul_exp δ hδ hδ1).monotoneOn ⟨hS.1, hS.2⟩
    ⟨(by norm_num : (-2 : ℝ) ≤ 2), le_refl (2 : ℝ)⟩ hS.2
  rw [curvature_eq_profile _ _ _ hδ.ne', curvature_eq_profile _ _ _ hδ.ne', cosSum_zero]
  linarith

/-- **The curvature peaks are the lattice.** For `0 < δ ≤ 1`, `K(x, y) = K(0, 0)` exactly when
`x` and `y` are integers: `k` is injective on `[-2, 2]`, so equality forces `S = 2`, hence
`cos 2πx = cos 2πy = 1`. -/
theorem curvature_eq_origin_iff (δ x y : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    curvature δ x y = curvature δ 0 0 ↔ (∃ m : ℤ, x = m) ∧ ∃ n : ℤ, y = n := by
  have hS := abs_le.mp (abs_cosSum_le x y)
  rw [curvature_eq_profile _ _ _ hδ.ne', curvature_eq_profile _ _ _ hδ.ne', cosSum_zero,
    ← cos_two_pi_mul_eq_one_iff, ← cos_two_pi_mul_eq_one_iff]
  have hx := Real.cos_le_one (2 * π * x)
  have hy := Real.cos_le_one (2 * π * y)
  constructor
  · intro h
    have h' : cosSum x y * Real.exp (-2 * bumpConst * δ ^ 2 * cosSum x y) =
        2 * Real.exp (-2 * bumpConst * δ ^ 2 * 2) := by linarith
    have h2 := (strictMonoOn_mul_exp δ hδ hδ1).injOn ⟨hS.1, hS.2⟩
      ⟨(by norm_num : (-2 : ℝ) ≤ 2), le_refl (2 : ℝ)⟩ h'
    unfold cosSum at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : cosSum x y = 2 := by rw [cosSum, h1, h2]; norm_num
    rw [h3]

/-- **Lattice covering radius.** Every point of the plane lies within Euclidean distance
`1/√2` of a lattice point: round each coordinate, `|x - round x| ≤ 1/2`. -/
theorem exists_int_dist_le (x y : ℝ) :
    ∃ m n : ℤ, Real.sqrt ((x - m) ^ 2 + (y - n) ^ 2) ≤ 1 / Real.sqrt 2 := by
  refine ⟨round x, round y, ?_⟩
  have hx := abs_le.mp (abs_sub_round x)
  have hy := abs_le.mp (abs_sub_round y)
  have hx2 : (x - round x) ^ 2 ≤ 1 / 4 := by nlinarith
  have hy2 : (y - round y) ^ 2 ≤ 1 / 4 := by nlinarith
  calc √((x - round x) ^ 2 + (y - round y) ^ 2) ≤ √(1 / 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 1 / √2 := by rw [Real.sqrt_div' 1 (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]

/-- **Length factor.** For `0 < δ ≤ 1` the conformal length factor of `q`, namely `δ e^{φ}`
(so `q = (δ e^{φ})² (dx² + dy²)`), is at most `e^{2c} δ`, since `φ ≤ 2cδ² ≤ 2c`. -/
theorem lengthScale_le (δ x y : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ * Real.exp (bumpPotential δ x y) ≤ Real.exp (2 * bumpConst) * δ := by
  have hc := bumpConst_pos
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hcd : 0 ≤ bumpConst * δ ^ 2 := by positivity
  have hS := abs_le.mp (abs_cosSum_le x y)
  have hφ : bumpPotential δ x y ≤ 2 * bumpConst := by
    unfold bumpPotential
    nlinarith [mul_nonneg hcd (by linarith : (0 : ℝ) ≤ 2 - cosSum x y),
      mul_le_mul_of_nonneg_left hδ2 hc.le]
  calc δ * Real.exp (bumpPotential δ x y) ≤ δ * Real.exp (2 * bumpConst) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hφ) hδ.le
    _ = _ := mul_comm _ _

/-- **Chart radius arithmetic.** For `δ > 0` and `b ≤ δ/2`,
`(e^{2c} δ/√2 + b/2) e^{1/8} < 2δ`. With `e^{2c} δ/√2` the diameter bound for `(T², q)`
(not proved here), this is the inequality showing a chart of radius `2δ` is global. -/
theorem chart_radius_lt (δ b : ℝ) (hδ : 0 < δ) (hb : b ≤ δ / 2) :
    (Real.exp (2 * bumpConst) * δ / Real.sqrt 2 + b / 2) * Real.exp (1 / 8) < 2 * δ := by
  have hF : Real.exp (1 / 8) ≤ 8 / 7 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  have hE : Real.exp (2 * bumpConst) ≤ 8 / 7 :=
    (Real.exp_le_exp.mpr (by linarith [bumpConst_lt])).trans hF
  have hE0 := Real.exp_pos (2 * bumpConst)
  have hF0 := Real.exp_pos (1 / 8)
  have hsq : 1 ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : Real.exp (2 * bumpConst) * δ / √2 ≤ Real.exp (2 * bumpConst) * δ :=
    div_le_self (by positivity) hsq
  have hX : Real.exp (2 * bumpConst) * δ / √2 + b / 2 ≤ (8 / 7 + 1 / 4) * δ := by
    nlinarith
  calc (Real.exp (2 * bumpConst) * δ / √2 + b / 2) * Real.exp (1 / 8)
      ≤ ((8 / 7 + 1 / 4) * δ) * Real.exp (1 / 8) := mul_le_mul_of_nonneg_right hX hF0.le
    _ ≤ ((8 / 7 + 1 / 4) * δ) * (8 / 7) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ < 2 * δ := by linarith

end RicciFlow.Geometry.BumpyTorus
