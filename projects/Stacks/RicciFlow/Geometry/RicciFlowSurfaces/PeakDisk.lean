/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Scalar steps for curvature bounds on a positively curved sphere

Source: DG Stacks, *Ricci flow on surfaces, positive curvature*
(`riemannian-geometry/ricci-flow/surfaces/positive.html`, sections `#peak`, `#disk-area`,
`#round-metric`, `#opposite`, `#cos-distance`). This file proves the one-variable calculus
used there. The surface geometry itself is not proved here: geodesic polar coordinates; the
matrix estimate `∇² log R ≥ -A g` evaluated on the unit geodesic tangent, which produces the
hypothesis `v'' ≥ -A` below (a Laplacian bound alone controls only the trace: eigenvalues
`-2A, 0` have trace `-2A` but violate the directional bound `-A`); the upper sectional curvature
comparison `K = R/2 ≤ A/2` (from the maximum `A`), which gives the lower polar Jacobian bound;
and the injectivity bound that prevents double counting.

* **Peak spread** (`peak_spread`). Let `v` be a function of the distance `s` along a ray from a
  maximum point, with first and second derivatives `v'` and `v''` on `[0, s₀]`. If `v'(0) = 0`
  and `v'' ≥ -A` there, then `v(s) ≥ v(0) - A s² / 2` on `[0, s₀]`. With `v = log R` for the
  curvature `R`, `R(0) = A` and `s ≤ 1/√A`, this gives `R(s) ≥ e^{-1/2} A`
  (`peak_curvature_lower`).
* **Disk area** (`sq_div_pi_le_one_sub_cos`, `integral_model_disk_area`,
  `two_mul_sq_le_model_disk_area`, `two_div_le_model_disk_area`). For `0 ≤ x ≤ π/2`,
  `x² / π ≤ 1 - cos x` (from Jordan's inequality `sin x ≥ 2x/π`). The model area of a geodesic
  disk of radius `s` in constant curvature `H > 0` is
  `∫₀ˢ 2π sin(√H r)/√H dr = 2π (1 - cos(√H s)) / H`, and it is at least `2 s²` while
  `√H s ≤ π/2`. With `H = A/2` and `s = 1/√A` the bound reads `area ≥ 2/A`. The integral is a
  disk area on the round model only for `s ≤ π/√H`: at `H = 1`, `s = 2π` the formula gives `0`,
  although that ball covers the sphere. The application `√H s ≤ π/2` is in this range.
* **Cosine of distance** (`cosDist`, `cosDist_hessian`). On the unit sphere in latitude and
  longitude `(l, θ)`, with metric `g = dl² + cos² l dθ²`, the cosine of the distance to the point
  of latitude `v` and longitude `φ` is `F = b sin l + c cos l cos(θ - φ)`, `b = sin v`,
  `c = cos v`. The file proves the coordinate identities behind `∇²F = -F g`; the tensor
  statement itself is not proved here.
* **Lifts and the antipodal pair** (`sin_sq_lift`, `antipodal_lift`).
-/

open Real

namespace RicciFlow.Geometry.PeakDisk

/-- A function whose derivative exists and is nonnegative at every point of `[a, b]` is
monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

/-- **Peak spread.** Let `v` have derivative `v'`, and `v'` derivative `v''`, at each point of
`[0, s₀]`. Assume `v'(0) = 0` (the ray starts at a critical point of `v`) and `v'' ≥ -A` on
`[0, s₀]`. Then `v(s) ≥ v(0) - A s² / 2` for `0 ≤ s ≤ s₀`.

Proof: `v' + A s` has derivative `v'' + A ≥ 0`, so it is increasing and stays `≥ v'(0) = 0`
(this uses both `v'' ≥ -A` and `v'(0) = 0`). Then `v + A s²/2` has derivative `v' + A s ≥ 0`, so
it is increasing and stays `≥ v(0)`. No sign condition on `A` is needed. -/
theorem peak_spread {v v' v'' : ℝ → ℝ} {A s₀ : ℝ}
    (hd : ∀ s ∈ Set.Icc 0 s₀, HasDerivAt v (v' s) s ∧ HasDerivAt v' (v'' s) s)
    (h0 : v' 0 = 0) (hA : ∀ s ∈ Set.Icc 0 s₀, -A ≤ v'' s) :
    ∀ s ∈ Set.Icc 0 s₀, v 0 - A * s ^ 2 / 2 ≤ v s := by
  intro s hs
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 s₀ := ⟨le_rfl, hs.1.trans hs.2⟩
  have hslope : ∀ t ∈ Set.Icc 0 s₀, 0 ≤ v' t + A * t := by
    have hmono : MonotoneOn (fun t => v' t + A * t) (Set.Icc 0 s₀) :=
      monotoneOn_Icc_of_hasDerivAt (f' := fun t => v'' t + A)
        (fun t ht => ((hd t ht).2.add ((hasDerivAt_id' t).const_mul A)).congr_deriv
          (by ring))
        (fun t ht => by linarith [hA t ht])
    intro t ht
    have h := hmono h0mem ht ht.1
    simp only [h0, mul_zero, add_zero] at h
    exact h
  have hmono2 : MonotoneOn (fun t => v t + A * t ^ 2 / 2) (Set.Icc 0 s₀) :=
    monotoneOn_Icc_of_hasDerivAt (f' := fun t => v' t + A * t)
      (fun t ht => ((hd t ht).1.add (((hasDerivAt_pow 2 t).const_mul A).div_const 2)).congr_deriv
        (by norm_num; ring))
      hslope
  have h := hmono2 h0mem hs hs.1
  norm_num at h
  linarith

/-- **Curvature near a peak.** Write the curvature as `R = exp ∘ v`, so `v = log R`. If
`R(0) = A` (the maximum value), `v'(0) = 0` and `v'' ≥ -A` on `[0, s₀]`, then
`R(s) ≥ e^{-1/2} A` for `0 ≤ s ≤ s₀` with `s ≤ 1/√A`.

The hypothesis `exp (v 0) = A` forces `A > 0`. By `peak_spread`, `v(s) ≥ v(0) - A s²/2`, and
`s ≤ 1/√A` gives `A s² ≤ 1`. -/
theorem peak_curvature_lower {v v' v'' : ℝ → ℝ} {A s₀ : ℝ}
    (hd : ∀ s ∈ Set.Icc 0 s₀, HasDerivAt v (v' s) s ∧ HasDerivAt v' (v'' s) s)
    (h0 : v' 0 = 0) (hv : ∀ s ∈ Set.Icc 0 s₀, -A ≤ v'' s) (hR : Real.exp (v 0) = A) :
    ∀ s ∈ Set.Icc 0 s₀, s ≤ 1 / Real.sqrt A → Real.exp (-1 / 2) * A ≤ Real.exp (v s) := by
  intro s hs hsA
  have hA0 : 0 < A := hR ▸ Real.exp_pos _
  have h1 := peak_spread hd h0 hv s hs
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hle : s * Real.sqrt A ≤ 1 := by rwa [le_div_iff₀ hsqrt] at hsA
  have hsq' : (s * Real.sqrt A) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.1 hsqrt.le]
  rw [mul_pow, Real.sq_sqrt hA0.le] at hsq'
  rw [← hR, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Jordan step.** For `0 ≤ x ≤ π/2`, `x² / π ≤ 1 - cos x`.

The function `1 - cos x - x²/π` vanishes at `0` and has derivative `sin x - 2x/π`, which is
nonnegative on `[0, π/2]` by Jordan's inequality `2x/π ≤ sin x`. The bound fails at `x = π`,
where `1 - cos π - π²/π = 2 - π < 0`. -/
theorem sq_div_pi_le_one_sub_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π / 2) :
    x ^ 2 / π ≤ 1 - Real.cos x := by
  have hmono : MonotoneOn (fun t => 1 - Real.cos t - t ^ 2 / π) (Set.Icc 0 (π / 2)) :=
    monotoneOn_Icc_of_hasDerivAt (f' := fun t => Real.sin t - 2 * t / π)
      (fun t _ => (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).sub
        ((hasDerivAt_pow 2 t).div_const π)).congr_deriv (by norm_num))
      (fun t ht => by
        have h := Real.mul_le_sin ht.1 ht.2
        rw [div_mul_eq_mul_div] at h
        linarith)
  have h := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  norm_num at h
  linarith

/-- **Model disk area.** For every real `H` and `s`,
`∫₀ˢ 2π sin(√H r)/√H dr = 2π (1 - cos(√H s)) / H`.

For `H > 0` the integrand is the length `2π sn_H(r)` of the circle of radius `r` in the
surface of constant curvature `H`, so the integral is the area of the geodesic disk of radius
`s` there. For `H ≤ 0` Lean's conventions `√H = 0` and `x / 0 = 0` make both sides `0`. -/
theorem integral_model_disk_area (H s : ℝ) :
    ∫ r in (0 : ℝ)..s, 2 * π * Real.sin (Real.sqrt H * r) / Real.sqrt H =
      2 * π * (1 - Real.cos (Real.sqrt H * s)) / H := by
  rcases le_or_gt H 0 with hH | hH
  · have h : Real.sqrt H = 0 := Real.sqrt_eq_zero'.mpr hH
    simp [h]
  · have hq : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
    have hHq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH.le
    have hder : ∀ r ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun r => -(2 * π * Real.cos (Real.sqrt H * r) / H))
          (2 * π * Real.sin (Real.sqrt H * r) / Real.sqrt H) r := by
      intro r _
      refine ((((hasDerivAt_id' r).const_mul (Real.sqrt H)).cos.const_mul (2 * π)).div_const
        H).neg.congr_deriv ?_
      generalize Real.sqrt H = q at hq hHq ⊢
      subst hHq
      field_simp
    have hint : IntervalIntegrable (fun r => 2 * π * Real.sin (Real.sqrt H * r) / Real.sqrt H)
        MeasureTheory.volume 0 s :=
      (by fun_prop : Continuous fun r => 2 * π * Real.sin (Real.sqrt H * r) / Real.sqrt H)
        |>.intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp only [mul_zero, Real.cos_zero]
    ring

/-- **Disk area comparison.** For `H > 0`, `0 ≤ s` and `√H s ≤ π/2`, the model area of the
geodesic disk of radius `s` in curvature `H` is at least `2 s²`.

By `integral_model_disk_area` the area is `2π (1 - cos(√H s))/H`; the Jordan step
`sq_div_pi_le_one_sub_cos` at `x = √H s` (this is where `0 ≤ s` and `√H s ≤ π/2` are used)
gives `1 - cos(√H s) ≥ H s²/π`, and `H > 0` lets us divide by `H`. -/
theorem two_mul_sq_le_model_disk_area {H s : ℝ} (hH : 0 < H) (hs : 0 ≤ s)
    (hsH : Real.sqrt H * s ≤ π / 2) :
    2 * s ^ 2 ≤ ∫ r in (0 : ℝ)..s, 2 * π * Real.sin (Real.sqrt H * r) / Real.sqrt H := by
  rw [integral_model_disk_area, le_div_iff₀ hH]
  have hx := sq_div_pi_le_one_sub_cos (mul_nonneg (Real.sqrt_nonneg H) hs) hsH
  rw [mul_pow, Real.sq_sqrt hH.le] at hx
  have h2 := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * π)
  have e : 2 * π * (H * s ^ 2 / π) = 2 * s ^ 2 * H := by
    field_simp
  linarith

/-- **The disk of radius `1/√A`.** For `A > 0`, the model disk of radius `1/√A` in curvature
`A/2` has area at least `2/A`. This is `two_mul_sq_le_model_disk_area` with `H = A/2` and
`s = 1/√A`; there `√H s = 1/√2 ≤ π/2`. On the source page the model curvature `A/2` is the
upper bound `K = R/2 ≤ A/2` coming from the maximum `A`: upper sectional curvature comparison
gives the lower polar Jacobian bound, and injectivity prevents double counting. (The separate
lower bound `R ≥ e^{-1/2} A ≥ A/2` from `peak_curvature_lower` concerns the integrand of the
total curvature, not the area.) That comparison is not proved here. -/
theorem two_div_le_model_disk_area {A : ℝ} (hA : 0 < A) :
    2 / A ≤ ∫ r in (0 : ℝ)..1 / Real.sqrt A,
      2 * π * Real.sin (Real.sqrt (A / 2) * r) / Real.sqrt (A / 2) := by
  have hA2 : 0 < A / 2 := by positivity
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hbound : Real.sqrt (A / 2) * (1 / Real.sqrt A) ≤ π / 2 :=
    calc Real.sqrt (A / 2) * (1 / Real.sqrt A) ≤ Real.sqrt A * (1 / Real.sqrt A) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      _ = 1 := by field_simp
      _ ≤ π / 2 := by linarith [Real.two_le_pi]
  have h := two_mul_sq_le_model_disk_area hA2 (by positivity) hbound
  have e : 2 * (1 / Real.sqrt A) ^ 2 = 2 / A := by
    rw [div_pow, Real.sq_sqrt hA.le]
    ring
  rwa [e] at h

/-- **Cosine of distance on the unit sphere.** In latitude `l` and longitude `θ`, the unit
sphere point is `(cos l cos θ, cos l sin θ, sin l)`. For the point of latitude `v` and longitude
`φ`, set `b = sin v` and `c = cos v`. The cosine of the spherical distance between the two points
is their inner product `b sin l + c cos l cos(θ - φ)`, which is this function. -/
noncomputable def cosDist (b c φ l θ : ℝ) : ℝ :=
  b * Real.sin l + c * Real.cos l * Real.cos (θ - φ)

/-- The latitude derivative `∂_l F = b cos l - c sin l cos(θ - φ)` of `F = cosDist b c φ`. -/
noncomputable def cosDistLat (b c φ l θ : ℝ) : ℝ :=
  b * Real.cos l - c * Real.sin l * Real.cos (θ - φ)

/-- The longitude derivative `∂_θ F = -c cos l sin(θ - φ)` of `F = cosDist b c φ`; it does not
involve `b`. -/
noncomputable def cosDistLon (c φ l θ : ℝ) : ℝ :=
  -(c * Real.cos l * Real.sin (θ - φ))

/-- **Hessian of the cosine of distance.** For the round metric `g = dl² + cos² l dθ²` the
nonzero Christoffel symbols are `Γ^l_θθ = sin l cos l` and `Γ^θ_lθ = -tan l`, so the Hessian
entries `∇²_{ij}F = ∂_i ∂_j F - Γ^k_ij ∂_k F` are
`∇²_ll F = ∂²_l F`, `∇²_lθ F = ∂_l ∂_θ F + tan l ∂_θ F` and
`∇²_θθ F = ∂²_θ F - sin l cos l ∂_l F`. For `F = cosDist b c φ` this theorem shows, one variable
at a time with `HasDerivAt`:

1. `∂_l F = cosDistLat` and `∂_θ F = cosDistLon`;
2. `∂²_l F = -F`, that is `∇²_ll F = -F g_ll`;
3. `∂_l ∂_θ F + tan l ∂_θ F = 0` where `cos l ≠ 0` (off the poles), that is `∇²_lθ F = 0`;
4. `∂²_θ F - sin l cos l ∂_l F = -cos² l F`, that is `∇²_θθ F = -F g_θθ`.

With the Christoffel symbols of `g` these say `∇²F = -F g`; the symbols themselves are not
computed in this file, so that tensor statement is not proved here. No relation
between `b` and `c` is needed. -/
theorem cosDist_hessian (b c φ l θ : ℝ) :
    HasDerivAt (fun x => cosDist b c φ x θ) (cosDistLat b c φ l θ) l ∧
      HasDerivAt (fun y => cosDist b c φ l y) (cosDistLon c φ l θ) θ ∧
      HasDerivAt (fun x => cosDistLat b c φ x θ) (-cosDist b c φ l θ) l ∧
      (∃ D, HasDerivAt (fun x => cosDistLon c φ x θ) D l ∧
        (Real.cos l ≠ 0 → D + Real.tan l * cosDistLon c φ l θ = 0)) ∧
      ∃ D, HasDerivAt (fun y => cosDistLon c φ l y) D θ ∧
        D - Real.sin l * Real.cos l * cosDistLat b c φ l θ =
          -Real.cos l ^ 2 * cosDist b c φ l θ := by
  refine ⟨?_, ?_, ?_, ⟨c * Real.sin l * Real.sin (θ - φ), ?_, ?_⟩,
    ⟨-(c * Real.cos l * Real.cos (θ - φ)), ?_, ?_⟩⟩
  · exact (((Real.hasDerivAt_sin l).const_mul b).add
      (((Real.hasDerivAt_cos l).const_mul c).mul_const (Real.cos (θ - φ)))).congr_deriv
      (by unfold cosDistLat; ring)
  · exact ((hasDerivAt_const θ (b * Real.sin l)).add
      (((hasDerivAt_id' θ).sub_const φ).cos.const_mul (c * Real.cos l))).congr_deriv
      (by unfold cosDistLon; ring)
  · exact (((Real.hasDerivAt_cos l).const_mul b).sub
      (((Real.hasDerivAt_sin l).const_mul c).mul_const (Real.cos (θ - φ)))).congr_deriv
      (by unfold cosDist; ring)
  · exact (((Real.hasDerivAt_cos l).const_mul c).mul_const (Real.sin (θ - φ))).neg.congr_deriv
      (by ring)
  · intro hl
    unfold cosDistLon
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  · exact (((hasDerivAt_id' θ).sub_const φ).sin.const_mul (c * Real.cos l)).neg.congr_deriv
      (by ring)
  · unfold cosDistLat cosDist
    linear_combination (c * Real.cos l * Real.cos (θ - φ)) * Real.sin_sq_add_cos_sq l

/-- **Distance between lifts.** Let `b² + c² = 1` and let `d` satisfy
`cos d = b² + c² cos φ`; this is the cosine of the distance between the points of latitude `v`
and longitudes `0` and `φ` when `b = sin v`, `c = cos v`. Then
`sin² d = (c sin φ)² + (b c (1 - cos φ))²`, a sum of two squares. Both hypotheses are used:
`sin² d = 1 - cos² d`, and the algebra uses `b² + c² = 1` and `sin² φ + cos² φ = 1`. -/
theorem sin_sq_lift {b c φ d : ℝ} (hbc : b ^ 2 + c ^ 2 = 1)
    (hd : Real.cos d = b ^ 2 + c ^ 2 * Real.cos φ) :
    Real.sin d ^ 2 = (c * Real.sin φ) ^ 2 + (b * c * (1 - Real.cos φ)) ^ 2 := by
  rw [Real.sin_sq, hd]
  linear_combination (-(1 + b ^ 2 + Real.cos φ ^ 2 * c ^ 2)) * hbc +
    (-c ^ 2) * Real.sin_sq_add_cos_sq φ

/-- **The antipodal pair.** Take the two points of latitude `v` at longitudes `0` and `π`
(`φ = π`, `b = sin v`, `c = cos v`). For `0 ≤ v ≤ π/2` their spherical distance is
`arccos(sin² v + cos² v cos π) = π - 2v`, and for `0 < v` the half-circle of latitude `v`
joining them has length `π cos v < π`. At `v = 0` (the equator) the points are antipodal. -/
theorem antipodal_lift {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π / 2) :
    Real.arccos (Real.sin v ^ 2 + Real.cos v ^ 2 * Real.cos π) = π - 2 * v ∧
      (0 < v → π * Real.cos v < π) := by
  constructor
  · have e : Real.sin v ^ 2 + Real.cos v ^ 2 * Real.cos π = Real.cos (π - 2 * v) := by
      rw [Real.cos_pi, Real.cos_pi_sub, Real.cos_two_mul]
      linear_combination Real.sin_sq_add_cos_sq v
    rw [e, Real.arccos_cos (by linarith) (by linarith)]
  · intro hv
    have h : Real.cos v < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hv
    rw [Real.cos_zero] at h
    nlinarith [Real.pi_pos]

end RicciFlow.Geometry.PeakDisk
