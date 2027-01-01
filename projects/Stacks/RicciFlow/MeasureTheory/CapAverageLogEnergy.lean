/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Cap averages, a logarithmic map of small energy, and the disk constants

Source: Differential Geometry Stacks Project, *Geometric measure theory, Chapter 14 §2: Why the
width is positive* (`geometric-measure-theory/positive-sweepout.html`). The page proves that a
sphere sweepout of a compact target `M ⊂ ℝ^N` whose slices all have energy below a threshold
`ε₀ > 0` is null-homotopic, by averaging each slice over round balls of the parameter sphere and
projecting the averages back to `M`. The topology (the retraction `P` onto `M`, the homotopy of
the suspension, the Poincaré inequality on round balls of the sphere) is **not proved here**.
This file checks the explicit calculations of the page.

* The `#compute` fold-out (inside the `#average` section, with the `#average-cap` figure). On
  the unit sphere, with `θ` the angle from the north pole, the height `cos θ` has area weight
  `2π sin θ dθ`. After cancelling `2π`, the mean height of the cap `0 ≤ θ ≤ r` is
  `(∫₀^r cos θ sin θ dθ) / (1 - cos r)`. `integral_cos_mul_sin` computes the numerator
  `sin² r / 2`; `capMean_formula` shows that for `0 < r ≤ π` the mean is `(1 + cos r) / 2`, a
  nonnegative number whose gap to `1` is `(1 - cos r) / 2` (the page's distance to the sphere;
  the bound `≤ 1` and the distance interpretation are not proved here); `capMean_eq_zero_iff`
  shows it is `0` (the center, where radial projection fails) exactly at `r = π`; `tendsto_capMean`
  shows the mean tends to `1` as `r ↓ 0`; `capMean_widget` checks the figure's reading at
  `r = 90°` (mean `0.5`, distance `0.5`).
* The `#diameter` fold-out (inside the `#mean` section). For `0 < δ < 1` and `L = log (1/δ)`,
  the angle `logAngle δ r = π log (δ / r) / L` runs from `π` at `r = δ²` to `0` at `r = δ`
  (`logAngle_endpoints`), so on the page the map `(cos u, sin u, 0)` of the annulus
  `δ² ≤ r ≤ δ` reaches two antipodal points. Its derivative is `-π / (r L)`
  (`hasDerivAt_logAngle`), the one-variable integral `π ∫_{δ²}^δ u'(r)² r dr` equals `π³ / L`
  (`logAngle_energy`), and this tends to `0` as `δ ↓ 0` (`tendsto_logEnergy`). The page reads
  the integral as the energy of the map and concludes that small energy does not give a small
  image; the map itself and its energy are not constructed here.
* The `#balls` section and the `#disk-bound` boxed item. The Jacobian factors of the
  substitution `z = (1 - t) x + t y` are at most `4` on each half of `[0, 1]`
  (`inv_one_sub_sq_le_four`, `inv_sq_le_four`), and `disk_constant` turns the double-integral
  bound with constant `(2r)² · 4 = 16 r²` and the variance identity into the constant `8 / π`
  of the disk inequality. The variance identity itself is `sum_sum_sq_sub` and
  `integral_integral_sq_sub` of `RicciFlow.Analysis.SegmentPoincare` (the related development, not restated).
* The `#large` fold-out (inside the `#balls` section). `norm_sub_sq_le` is the pointwise
  chain inequality `|f_i - f_j|² ≤ 2 (|f - f_i|² + |f - f_j|²)`; `capArea` computes the cap
  area `2π (1 - cos r)` and its lower bound `2π (1 - cos 1)` for `1 ≤ r ≤ π`;
  `sum_sq_sub_const` and `sum_sq_sub_mean_le` say, for finitely many weighted values, that the
  weighted mean minimizes the squared error among constants; `sphere_sum_sq_sub_const` is the
  identity "replacing `f` by `f - c` adds `4π c²`" when the weights have total `4π` and
  `f` has weighted sum zero. The integral forms over a ball are **not proved here**.
* The `#mean` section. `threshold` checks that `ε₀ = η² / (4 C)` works: if
  `dist (f_B, M)² ≤ C E` and `E < ε₀`, then `dist (f_B, M) < η / 2`.
-/

namespace RicciFlow.MeasureTheory.CapAverageLogEnergy

open Real Filter Topology

/-! ### The cap average of the identity map -/

/-- **Numerator of the cap mean.** `∫₀^r cos θ sin θ dθ = sin² r / 2` for every real `r`
(the height `cos θ` against the latitude weight `sin θ`, with `2π` cancelled). -/
theorem integral_cos_mul_sin (r : ℝ) :
    (∫ θ in (0 : ℝ)..r, Real.cos θ * Real.sin θ) = Real.sin r ^ 2 / 2 := by
  simp_rw [mul_comm (Real.cos _)]
  rw [integral_sin_mul_cos₁]
  simp

/-- **The cap mean of the identity.** For a cap radius `0 < r ≤ π` the normalizing area
`1 - cos r` (the cap area divided by `2π`) is positive, the mean height
`(∫₀^r cos θ sin θ dθ) / (1 - cos r)` equals `(1 + cos r) / 2`, this number is nonnegative,
and `1` minus it is `(1 - cos r) / 2`. Since the mean point `(0, 0, (1 + cos r) / 2)` has height
in `[0, 1]`, the last quantity is its distance to the unit sphere (the bound `≤ 1` and this
interpretation are not proved here). The identity `sin² r = (1 - cos r)(1 + cos r)` gives the
formula; `r > 0` and `r ≤ π` are used only for `cos r < 1`. The positive radius is needed: at
`r = 0` Lean evaluates the quotient as `0 / 0 = 0`, while its continuous extension from
`r > 0` has value `1`. -/
theorem capMean_formula (r : ℝ) (hr : 0 < r) (hrπ : r ≤ π) :
    0 < 1 - Real.cos r ∧
      (∫ θ in (0 : ℝ)..r, Real.cos θ * Real.sin θ) / (1 - Real.cos r) =
        (1 + Real.cos r) / 2 ∧
      0 ≤ (1 + Real.cos r) / 2 ∧ 1 - (1 + Real.cos r) / 2 = (1 - Real.cos r) / 2 := by
  have hcos : Real.cos r < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hrπ hr
  have hpos : 0 < 1 - Real.cos r := by linarith
  refine ⟨hpos, ?_, by linarith [Real.neg_one_le_cos r], by ring⟩
  rw [integral_cos_mul_sin, Real.sin_sq, div_eq_iff hpos.ne']
  ring

/-- **The mean reaches the center only at `r = π`.** For `0 ≤ r ≤ π`, the mean height
`(1 + cos r) / 2` vanishes exactly when `r = π`: there the mean is the center of the sphere,
where radial projection is undefined. Uses that `cos` is injective on `[0, π]`. -/
theorem capMean_eq_zero_iff (r : ℝ) (hr : 0 ≤ r) (hrπ : r ≤ π) :
    (1 + Real.cos r) / 2 = 0 ↔ r = π := by
  constructor
  · intro h
    have hc : Real.cos r = Real.cos π := by rw [Real.cos_pi]; linarith
    exact Real.injOn_cos ⟨hr, hrπ⟩ ⟨Real.pi_pos.le, le_rfl⟩ hc
  · rintro rfl
    simp

/-- **The mean tends to the north pole.** As `r ↓ 0` the mean height
`(∫₀^r cos θ sin θ dθ) / (1 - cos r)` tends to `1`: on `0 < r < π` it equals
`(1 + cos r) / 2` by `capMean_formula`, which is continuous with value `1` at `0`. -/
theorem tendsto_capMean :
    Tendsto (fun r => (∫ θ in (0 : ℝ)..r, Real.cos θ * Real.sin θ) / (1 - Real.cos r))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : Tendsto (fun r : ℝ => (1 + Real.cos r) / 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (show Continuous (fun r : ℝ => (1 + Real.cos r) / 2) by fun_prop).tendsto 0
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with r hr
  exact ((capMean_formula r hr.1 hr.2.le).2.1).symm

/-- **The figure's reading at `90°`.** At cap radius `r = π / 2` the mean height is `1 / 2`
and its distance `(1 - cos r) / 2` to the sphere is `1 / 2` (the figure shows `0.5000` and
`0.5000`). -/
theorem capMean_widget :
    (∫ θ in (0 : ℝ)..π / 2, Real.cos θ * Real.sin θ) / (1 - Real.cos (π / 2)) = 1 / 2 ∧
      (1 - Real.cos (π / 2)) / 2 = 1 / 2 := by
  refine ⟨?_, by simp⟩
  rw [(capMean_formula (π / 2) (by positivity) (by linarith [Real.pi_pos])).2.1]
  simp

/-! ### A map of small energy that reaches antipodal points -/

/-- The angle of the logarithmic map: `logAngle δ r = π log (δ / r) / log (1 / δ)`, where `r`
is the Euclidean distance to the origin in stereographic coordinates. On the annulus
`δ² ≤ r ≤ δ` it runs from `π` down to `0`; the map is `(cos u, sin u, 0)` with `u = logAngle δ r`
there, `u = π` inside and `u = 0` outside (the extension is not formalized here). -/
noncomputable def logAngle (δ r : ℝ) : ℝ := π * Real.log (δ / r) / Real.log (1 / δ)

/-- **Endpoint values of the logarithmic angle.** For `0 < δ < 1`, `L = log (1 / δ)` is
positive, `logAngle δ (δ²) = π` (since `δ / δ² = 1 / δ`) and `logAngle δ δ = 0`. Hence the
image points `(cos u, sin u)` on the two boundary circles are `(-1, 0)` and `(1, 0)`, at squared
distance `2²`, so the page's image has diameter at least `2`. -/
theorem logAngle_endpoints (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.log (1 / δ) ∧ logAngle δ (δ ^ 2) = π ∧ logAngle δ δ = 0 ∧
      Real.cos (logAngle δ (δ ^ 2)) = -1 ∧ Real.cos (logAngle δ δ) = 1 ∧
      (Real.cos (logAngle δ (δ ^ 2)) - Real.cos (logAngle δ δ)) ^ 2 +
        (Real.sin (logAngle δ (δ ^ 2)) - Real.sin (logAngle δ δ)) ^ 2 = 2 ^ 2 := by
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ hδ1)
  have h1 : logAngle δ (δ ^ 2) = π := by
    rw [logAngle, show δ / δ ^ 2 = 1 / δ by field_simp, mul_div_assoc, div_self hL.ne',
      mul_one]
  have h2 : logAngle δ δ = 0 := by simp [logAngle, div_self hδ.ne']
  refine ⟨hL, h1, h2, by simp [h1], by simp [h2], ?_⟩
  rw [h1, h2]
  norm_num

/-- **Derivative of the logarithmic angle.** For `δ > 0` and `r > 0`,
`d/dr logAngle δ r = -π / (r log (1 / δ))`, since `d/dr log (δ / r) = -1 / r`. As an ordinary
quotient this needs `δ ≠ 1` as well: at `δ = 1` the denominator `log (1 / δ)` is zero, Lean
sets `logAngle 1` identically zero and the right side to zero, so the formal identity still
holds. The annulus calculation (`#diameter`) uses `0 < δ < 1`. -/
theorem hasDerivAt_logAngle (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) :
    HasDerivAt (logAngle δ) (-π / (r * Real.log (1 / δ))) r := by
  have hq : HasDerivAt (fun x : ℝ => δ / x) (-δ / r ^ 2) r := by
    convert (hasDerivAt_inv hr.ne').const_mul δ using 1
    · ext x
      rw [div_eq_mul_inv]
    · ring
  have hlog := (hq.log (div_pos hδ hr).ne').const_mul π |>.div_const (Real.log (1 / δ))
  convert hlog using 1
  · rfl
  · field_simp

/-- **Energy of the logarithmic map.** For `0 < δ < 1` and `L = log (1 / δ)`, the integral
`π ∫_{δ²}^δ u'(r)² r dr`, which the page reads as the energy of `(cos u, sin u, 0)` on the
annulus in the flat chart (the factor `π`
is `2π` from the angular integral times `1/2` in the Dirichlet energy, and `|Df| = |u'|`
because the circle is parametrized by arc length; that reading is not proved here), equals
`π³ / L`. The integrand is
`π² / (L² r)` and `∫_{δ²}^δ dr / r = log (δ / δ²) = L`. -/
theorem logAngle_energy (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    π * (∫ r in (δ ^ 2)..δ, deriv (logAngle δ) r ^ 2 * r) = π ^ 3 / Real.log (1 / δ) := by
  obtain ⟨hL, -⟩ := logAngle_endpoints δ hδ hδ1
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hle : δ ^ 2 ≤ δ := by nlinarith
  have hcongr : Set.EqOn (fun r => deriv (logAngle δ) r ^ 2 * r)
      (fun r => π ^ 2 / Real.log (1 / δ) ^ 2 * r⁻¹) (Set.uIcc (δ ^ 2) δ) := by
    intro r hr
    rw [Set.uIcc_of_le hle] at hr
    have hr0 : 0 < r := hδ2.trans_le hr.1
    simp only
    rw [(hasDerivAt_logAngle δ r hδ hr0).deriv]
    field_simp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hδ2 hδ, show δ / δ ^ 2 = 1 / δ by field_simp]
  field_simp

/-- **The energy tends to zero.** `π³ / log (1 / δ) → 0` as `δ ↓ 0`, since
`log (1 / δ) = -log δ → +∞`. -/
theorem tendsto_logEnergy :
    Tendsto (fun δ => π ^ 3 / Real.log (1 / δ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact tendsto_const_nhds.div_atTop h

/-! ### The constant of the disk inequality -/

/-- **Jacobian on the first half.** For `t ≤ 1 / 2`, `(1 - t)⁻² ≤ 4`: the substitution
`z = (1 - t) x + t y` in the `x` integral has `dx = (1 - t)⁻² dz ≤ 4 dz`. -/
theorem inv_one_sub_sq_le_four (t : ℝ) (ht : t ≤ 1 / 2) : ((1 - t) ^ 2)⁻¹ ≤ 4 := by
  have h : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith
  calc ((1 - t) ^ 2)⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 4 := by norm_num

/-- **Jacobian on the second half.** For `t ≥ 1 / 2`, `t⁻² ≤ 4`: the substitution in the `y`
integral has `dy = t⁻² dz ≤ 4 dz`. -/
theorem inv_sq_le_four (t : ℝ) (ht : 1 / 2 ≤ t) : (t ^ 2)⁻¹ ≤ 4 := by
  have h : 1 / 4 ≤ t ^ 2 := by nlinarith
  calc (t ^ 2)⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 4 := by norm_num

/-- **Assembly of the constant `8 / π`.** On a disk `D` of radius `r > 0` and area `π r²`,
write `Q = ∫_{D×D} |f(x) - f(y)|²`, `X = ∫_D |f - f_D|²` and `Y = ∫_D |Df|²`. If
`Q ≤ (2r)² · 4 · |D| · Y` (the segment bound: `|x - y|² ≤ (2r)²`, Jacobian at most `4`) and
`Q = 2 |D| X` (the variance identity), then `X / |D| ≤ (8 / π) Y`: the coefficient
`8 r² / |D| = 8 / π` does not depend on the scale. Only `r ≠ 0` is used. -/
theorem disk_constant (r Q X Y : ℝ) (hr : 0 < r)
    (hQ : Q ≤ (2 * r) ^ 2 * 4 * (π * r ^ 2) * Y) (hvar : Q = 2 * (π * r ^ 2) * X) :
    X / (π * r ^ 2) ≤ 8 / π * Y := by
  have hD : 0 < π * r ^ 2 := by positivity
  have hX : X ≤ 8 * r ^ 2 * Y := by
    have h2 : 2 * (π * r ^ 2) * X ≤ 2 * (π * r ^ 2) * (8 * r ^ 2 * Y) := by
      rw [← hvar]
      linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  rw [div_le_iff₀ hD]
  calc X ≤ 8 * r ^ 2 * Y := hX
    _ = 8 / π * Y * (π * r ^ 2) := by field_simp

/-! ### Chains of balls and the whole sphere -/

/-- **Chain inequality, pointwise.** In a seminormed group,
`‖a - b‖² ≤ 2 (‖x - a‖² + ‖x - b‖²)`: the triangle inequality and `(p + q)² ≤ 2 (p² + q²)`.
With `x = f(y)`, `a = f_i`, `b = f_j` and integration over an overlap `U` this gives
`|U| |f_i - f_j|² ≤ 2 ∫_U (|f - f_i|² + |f - f_j|²)` (the integration is not done here). -/
theorem norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) := by
  have h : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
    calc ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := norm_sub_le_norm_sub_add_norm_sub a x b
      _ = ‖x - a‖ + ‖x - b‖ := by rw [norm_sub_rev a x]
  have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x - a‖ - ‖x - b‖)]

/-- **Area of a cap of radius at least one.** The integral identity
`2π ∫₀^r sin θ dθ = 2π (1 - cos r)` holds for every real `r`. It is the area of the geodesic
cap of radius `r` on the unit sphere only for `0 ≤ r ≤ π`: at `r = 2π` the formula gives zero,
while the geodesic ball is the whole sphere. For `1 ≤ r ≤ π` the area is at least
`2π (1 - cos 1)`, the area of a cap of radius one, since `cos` decreases on `[0, π]`. -/
theorem capArea (r : ℝ) (h1 : 1 ≤ r) (hrπ : r ≤ π) :
    2 * π * (∫ θ in (0 : ℝ)..r, Real.sin θ) = 2 * π * (1 - Real.cos r) ∧
      2 * π * (1 - Real.cos 1) ≤ 2 * π * (1 - Real.cos r) := by
  refine ⟨by rw [integral_sin, Real.cos_zero], ?_⟩
  have h : Real.cos r ≤ Real.cos 1 := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one hrπ h1
  have hp : 0 ≤ 2 * π := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hp

/-- **Squared error about a constant, finite form.** For real weights `w i` with total
`V = ∑ w i ≠ 0`, weighted mean `m = (∑ w i f i) / V` and any constant `c`,
`∑ w i (f i - c)² = ∑ w i (f i - m)² + V (m - c)²`: the mixed term `2 (m - c) ∑ w i (f i - m)`
vanishes. Nonnegativity of the weights is not needed. -/
theorem sum_sq_sub_const {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hV : ∑ i, w i ≠ 0) :
    ∑ i, w i * (f i - c) ^ 2 =
      (∑ i, w i * (f i - (∑ j, w j * f j) / ∑ j, w j) ^ 2) +
        (∑ i, w i) * ((∑ j, w j * f j) / (∑ j, w j) - c) ^ 2 := by
  set V := ∑ i, w i with hVdef
  set S := ∑ i, w i * f i with hS
  set A := ∑ i, w i * f i ^ 2 with hA
  have expand : ∀ c : ℝ, ∑ i, w i * (f i - c) ^ 2 = A - S * (2 * c) + V * c ^ 2 := by
    intro c
    have e : ∀ i, w i * (f i - c) ^ 2 = w i * f i ^ 2 - w i * f i * (2 * c) + w i * c ^ 2 :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
  rw [expand c, expand (S / V)]
  field_simp
  ring

/-- **The mean minimizes the squared error.** For nonnegative weights with nonzero total,
`∑ w i (f i - m)² ≤ ∑ w i (f i - c)²` for every constant `c`, where `m` is the weighted mean.
This is `sum_sq_sub_const` with `V (m - c)² ≥ 0`, which uses `w i ≥ 0`. -/
theorem sum_sq_sub_mean_le {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hV : ∑ i, w i ≠ 0) :
    ∑ i, w i * (f i - (∑ j, w j * f j) / ∑ j, w j) ^ 2 ≤ ∑ i, w i * (f i - c) ^ 2 := by
  rw [sum_sq_sub_const w f c hV]
  have hV0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have := mul_nonneg hV0 (sq_nonneg ((∑ j, w j * f j) / (∑ j, w j) - c))
  linarith

/-- **Shifting a mean-zero function on the sphere.** If the weights have total `4π` (the area
of the unit sphere) and `∑ w i f i = 0`, then `∑ w i (f i - c)² = ∑ w i f i² + 4π c²` for every
constant `c`. -/
theorem sphere_sum_sq_sub_const {ι : Type*} [Fintype ι] (w f : ι → ℝ) (c : ℝ)
    (hmean : ∑ i, w i * f i = 0) (hV : ∑ i, w i = 4 * π) :
    ∑ i, w i * (f i - c) ^ 2 = (∑ i, w i * f i ^ 2) + 4 * π * c ^ 2 := by
  have e : ∀ i, w i * (f i - c) ^ 2 = w i * f i ^ 2 - w i * f i * (2 * c) + w i * c ^ 2 :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hmean, hV]
  ring

/-! ### The threshold -/

/-- **The threshold `ε₀ = η² / (4 C)`.** Let `C > 0` and `η > 0` (the tube radius). If
`D ≥ 0` (the distance of a ball average to `M`) satisfies `D² ≤ C E` and the energy satisfies
`E < η² / (4 C)`, then `D < η / 2`: indeed `D² < η² / 4`. -/
theorem threshold (C η E D : ℝ) (hC : 0 < C) (hη : 0 < η) (hE : E < η ^ 2 / (4 * C))
    (hD : 0 ≤ D) (hDE : D ^ 2 ≤ C * E) : D < η / 2 := by
  have hlt : C * E < η ^ 2 / 4 := by
    calc C * E < C * (η ^ 2 / (4 * C)) := mul_lt_mul_of_pos_left hE hC
      _ = η ^ 2 / 4 := by field_simp
  by_contra h
  have h' : η / 2 ≤ D := not_lt.mp h
  nlinarith [mul_le_mul h' h' (by positivity) hD]

end RicciFlow.MeasureTheory.CapAverageLogEnergy
