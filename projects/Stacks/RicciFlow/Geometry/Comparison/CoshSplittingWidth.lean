/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Scalar steps of the cosh splitting criterion

Source: Differential Geometry Stacks Project,
`geometric-analysis/harmonic-functions/cosh.html` (sections `#model`, `#slice`,
`#curvature`, `#width`, `#endpoints`). The page marks the argument as a working argument
that has not been independently reviewed; this file checks its one-variable steps.

Fix `a > 0`. The model metric is `g = dt² + C(t)² g_N` on `ℝ × N`, where `N` has dimension `m`
and the warping function is `C(t) = cosh(a t)`. The slice `{t} × N` has mean curvature
`m b(t)` with `b(t) = C′(t)/C(t) = a tanh(a t)`.

* Model (`hasDerivAt_warp`, `deriv_warp_div_warp`, `deriv_warp_sq`, `deriv_deriv_warp`):
  `C′ = a sinh(a t)`, `C′/C = b`, `(C′)² = a²(C² − 1)` and `C″ = a² C`.
* `slope_strictMono`: `b` is strictly increasing. This is what turns a mean-curvature
  inequality into a length inequality.
* `tendsto_distant_bound`: `m a / tanh(a r) → m a` as `r → ∞`. For the distance `r` from a
  point, Laplacian comparison gives only `Δ(R − r) ≥ −m a coth(a r)`, and for `m > 0` this
  bound is always below `−m a`. By contrast, the distance `R − t` to the slice `t = R` (on the
  side `t < R`) has Laplacian `−m a tanh(a t)`, which is zero at `t = 0`.
* `ricci_identity`: for a unit vector `X` tangent to the slice, with the standard
  warped-product plane curvatures `K_rad = −C″/C` and `K_tan,i = κ_i/C² − (C′/C)²`
  (`κ_i` the fibre plane curvatures, summing to `Ric_N(X̄, X̄)`), one has
  `Ric_g(X, X) + m a² = (Ric_N(X̄, X̄) + (m − 1) a²)/C²`. So `Ric_g ≥ −m a²` in these
  directions exactly when `Ric_N ≥ −(m − 1) a²`. The plane-curvature formulas themselves
  are inputs here, not proved here; Ziyang Qin's `DifferentialGeometry` library computes
  them in `Geometry/Curvature/WarpedProduct.lean`.
* `hasDerivAt_energy`, `integral_energy`: for the test function `f(s) = C(s − L)`,
  `(f f′)′ = (f′)² + a² f²`, so `∫₀ᴰ ((f′)² + a² f²) ds = [f f′]₀ᴰ`. Summed over `m` parallel
  unit normals, the interior term of the second variation is `∫₀ᴰ (m (f′)² − Ric(T, T) f²) ds`.
  If `Ric(T, T) ≥ −m a²` it is at most `m ∫₀ᴰ ((f′)² + a² f²) ds = m [f f′]₀ᴰ`. This is an
  upper bound in general and an equality in the model, where `Ric(∂_t, ∂_t) = −m a²`.
* `width_bound`: if the summed second variation along a segment of length `D` is
  nonnegative (so `0 ≤ m [f f′]₀ᴰ − H₋ f(0)² − H₊ f(D)²` by the bound above) and the end
  slices have mean curvatures `H₋ ≥ m b(L₋)` and `H₊ ≥ m b(L₊)`,
  then `b(D − L₋) ≥ H₊/m ≥ b(L₊)` and hence `D ≥ L₋ + L₊`.
* `width_reading`: the resulting distance inequality `t₊ + t₋ ≤ 0`.

The model itself attains equality in `width_bound`: with `a = 1`, `m = 2`, `L₋ = 1`,
`L₊ = 2`, `D = 3` and `H± = m b(L±)` the second-variation expression vanishes.
-/

open Filter Topology

namespace RicciFlow.Geometry.CoshSplittingWidth

/-- The warping function `C(t) = cosh(a t)` of the model metric `dt² + C(t)² g_N`.
It is positive and even, with `C(0) = 1`. -/
noncomputable def warp (a t : ℝ) : ℝ := Real.cosh (a * t)

/-- The logarithmic derivative `b(t) = C′(t)/C(t) = a tanh(a t)` of the warping function.
The slice `{t} × N` of the model has mean curvature `m b(t)` (unit normal `∂_t`). -/
noncomputable def slope (a t : ℝ) : ℝ := a * Real.tanh (a * t)

/-- The second-variation test function `f(s) = C(s − L)`, the warping function recentred at
`L`. Along a unit-speed `∂_t`-segment starting at the slice `t = −L` it is the restriction
of `C`. -/
noncomputable def testFn (a L s : ℝ) : ℝ := warp a (s - L)

/-- The chain rule for `t ↦ cosh(a t)`: `C′(t) = a sinh(a t)`. -/
theorem hasDerivAt_warp : ∀ (a t : ℝ), HasDerivAt (warp a) (a * Real.sinh (a * t)) t := by
  intro a t
  have h : HasDerivAt (fun x => a * x) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 := (Real.hasDerivAt_cosh (a * t)).comp t h
  rw [mul_comm]
  exact h2

/-- The derivative of `C` as a function: `C′ = a sinh(a ·)`. -/
theorem deriv_warp (a : ℝ) : deriv (warp a) = fun t => a * Real.sinh (a * t) :=
  funext fun t => (hasDerivAt_warp a t).deriv

/-- The logarithmic derivative of the warping function is `b`: `C′/C = a tanh(a t)`. -/
theorem deriv_warp_div_warp : ∀ (a t : ℝ), deriv (warp a) t / warp a t = slope a t := by
  intro a t
  simp only [deriv_warp, warp, slope, Real.tanh_eq_sinh_div_cosh, mul_div_assoc]

/-- The first-order identity `(C′)² = a²(C² − 1)`, from `cosh² − sinh² = 1`. This is the
identity that makes the Ricci normalization of `ricci_identity` come out as `(m − 1)a²`. -/
theorem deriv_warp_sq : ∀ (a t : ℝ), deriv (warp a) t ^ 2 = a ^ 2 * (warp a t ^ 2 - 1) := by
  intro a t
  simp only [deriv_warp, warp, mul_pow, Real.sinh_sq]

/-- The model equation `C″ = a² C`: the radial plane curvature `−C″/C` is `−a²`. -/
theorem deriv_deriv_warp : ∀ (a t : ℝ), deriv (deriv (warp a)) t = a ^ 2 * warp a t := by
  intro a t
  rw [deriv_warp]
  have h : HasDerivAt (fun x => a * x) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 := ((Real.hasDerivAt_sinh (a * t)).comp t h).const_mul a
  refine h2.deriv.trans ?_
  unfold warp
  ring

/-- `tanh` is strictly increasing on `ℝ` (via its inverse `artanh`). -/
theorem tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  by_contra h
  have h2 := Real.artanh_le_artanh (Real.neg_one_lt_tanh y) (Real.tanh_lt_one x) (not_lt.1 h)
  rw [Real.artanh_tanh, Real.artanh_tanh] at h2
  linarith

/-- For `a > 0` the slice mean-curvature profile `b(t) = a tanh(a t)` is strictly increasing.
This converts the comparison `b(D − L₋) ≥ b(L₊)` into `D − L₋ ≥ L₊` in `width_bound`.
(For `a = 0`, `b ≡ 0` and no such conversion is possible.) -/
theorem slope_strictMono : ∀ {a : ℝ}, 0 < a → StrictMono (slope a) := by
  intro a ha x y hxy
  exact mul_lt_mul_of_pos_left (tanh_strictMono (mul_lt_mul_of_pos_left hxy ha)) ha

/-- `b` is odd: `b(−t) = −b(t)`. -/
theorem slope_neg (a t : ℝ) : slope a (-t) = -slope a t := by
  simp only [slope, mul_neg, Real.tanh_neg]

/-- `tanh x → 1` as `x → ∞`, from `tanh x = (1 − e^{−2x})/(1 + e^{−2x})`. -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : ∀ x, Real.tanh x = (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) := by
    intro x
    rw [Real.tanh_eq]
    have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h1 : 0 < Real.exp x + Real.exp (-x) := by positivity
    have h2 : 0 < 1 + Real.exp (-x) ^ 2 := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne']
    linear_combination 2 * Real.exp (-x) * hx
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have h3 : Tendsto (fun x => (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2)) atTop
      (𝓝 ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
    (tendsto_const_nhds.sub h0).div (tendsto_const_nhds.add h0) (by norm_num)
  rw [show ((1 : ℝ) - 0 ^ 2) / (1 + 0 ^ 2) = 1 by norm_num] at h3
  rw [show Real.tanh = fun x => (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) from funext h]
  exact h3

/-- The distant-point Laplacian bound. Let `r` be the distance from a point. Under
`Ric ≥ −m a²`, Laplacian comparison gives only `Δ(R − r) ≥ −m a coth(a r) = −m a / tanh(a r)`.
This theorem proves that the coefficient `m a / tanh(a r)` tends to `m a` as `r → ∞`. For
`m > 0` and `r > 0` the coefficient is positive and stays above `m a`, because `tanh < 1`
(Mathlib's `Real.tanh_lt_one`; only the limit is proved here). So the bound is strictly below
`−m a`, even at the middle of the model. A slice does better: in the model the distance to the
slice `t = R`, on the side `t < R`, is `R − t`, and `Δ(R − t) = −m b(t) = −m a tanh(a t)`, which
is zero at `t = 0`. The hypothesis `a > 0` is used so that `a r → ∞`. -/
theorem tendsto_distant_bound : ∀ {a : ℝ}, 0 < a → ∀ (m : ℝ),
    Tendsto (fun r : ℝ => m * a / Real.tanh (a * r)) atTop (𝓝 (m * a)) := by
  intro a ha m
  have h := tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop ha)
  have h2 := (tendsto_const_nhds (x := m * a)).div h one_ne_zero
  rw [div_one] at h2
  exact h2

/-- The Ricci identity of the model in a slice direction, in scalar form.

Let `X` be a `g`-unit vector tangent to the slice `{t} × N` (`N` of dimension `m ≥ 1`), and
complete it with `∂_t` and `m − 1` further slice directions. The standard warped-product
formulas give the plane curvatures `K(X, ∂_t) = −C″/C` and
`K(X, e_i) = κ_i/C² − (C′/C)²`, where `κ_i` are the `g_N` plane curvatures, which sum to
`Ric_N(X̄, X̄)` for the `g_N`-unit vector `X̄ = C X`. These curvature formulas are inputs here,
not proved here (they are computed in Ziyang Qin's `DifferentialGeometry` library,
`Geometry/Curvature/WarpedProduct.lean`). The theorem proves, using `C″ = a²C` and
`(C′)² = a²(C² − 1)`,
`Ric_g(X, X) + m a² = (Ric_N(X̄, X̄) + (m − 1) a²)/C²`,
and therefore, since `C² > 0`, `Ric_g(X, X) ≥ −m a² ↔ Ric_N(X̄, X̄) ≥ −(m − 1) a²`. -/
theorem ricci_identity : ∀ (m : ℕ), 1 ≤ m → ∀ (a t ricN : ℝ) (κ : Fin (m - 1) → ℝ),
    ∑ i, κ i = ricN →
    (-deriv (deriv (warp a)) t / warp a t
        + ∑ i, (κ i / warp a t ^ 2 - (deriv (warp a) t / warp a t) ^ 2) + (m : ℝ) * a ^ 2
      = (ricN + ((m : ℝ) - 1) * a ^ 2) / warp a t ^ 2) ∧
    (-((m : ℝ) * a ^ 2) ≤ -deriv (deriv (warp a)) t / warp a t
        + ∑ i, (κ i / warp a t ^ 2 - (deriv (warp a) t / warp a t) ^ 2)
      ↔ -(((m : ℝ) - 1) * a ^ 2) ≤ ricN) := by
  intro m hm a t ricN κ hκ
  have hC : 0 < warp a t := Real.cosh_pos _
  have hC2 : 0 < warp a t ^ 2 := by positivity
  have hsum : ∑ i, (κ i / warp a t ^ 2 - (deriv (warp a) t / warp a t) ^ 2)
      = ricN / warp a t ^ 2 - ((m : ℝ) - 1) * (a ^ 2 * (warp a t ^ 2 - 1) / warp a t ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hκ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, div_pow, deriv_warp_sq]
  have hid : -deriv (deriv (warp a)) t / warp a t
        + ∑ i, (κ i / warp a t ^ 2 - (deriv (warp a) t / warp a t) ^ 2) + (m : ℝ) * a ^ 2
      = (ricN + ((m : ℝ) - 1) * a ^ 2) / warp a t ^ 2 := by
    rw [hsum, deriv_deriv_warp]
    field_simp
    ring
  refine ⟨hid, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : 0 ≤ (ricN + ((m : ℝ) - 1) * a ^ 2) / warp a t ^ 2 := by
      rw [← hid]
      linarith
    rw [le_div_iff₀ hC2, zero_mul] at h1
    linarith
  · have h1 : 0 ≤ (ricN + ((m : ℝ) - 1) * a ^ 2) / warp a t ^ 2 :=
      div_nonneg (by linarith) hC2.le
    rw [← hid] at h1
    linarith

/-- The chain rule for the inner map `u ↦ a (u − L)`. -/
theorem hasDerivAt_inner (a L s : ℝ) : HasDerivAt (fun u => a * (u - L)) a s := by
  simpa using ((hasDerivAt_id s).sub_const L).const_mul a

/-- `f′(s) = a sinh(a (s − L))` for the test function `f(s) = C(s − L)`. -/
theorem hasDerivAt_testFn (a L s : ℝ) :
    HasDerivAt (testFn a L) (a * Real.sinh (a * (s - L))) s := by
  have h := (Real.hasDerivAt_cosh (a * (s - L))).comp s (hasDerivAt_inner a L s)
  rw [mul_comm]
  exact h

/-- The derivative of the test function as a function. -/
theorem deriv_testFn (a L : ℝ) :
    deriv (testFn a L) = fun s => a * Real.sinh (a * (s - L)) :=
  funext fun s => (hasDerivAt_testFn a L s).deriv

/-- The pointwise integration-by-parts identity `(f f′)′ = (f′)² + a² f²` for
`f(s) = C(s − L)`; it holds because `f″ = a² f`. -/
theorem hasDerivAt_energy : ∀ (a L s : ℝ), HasDerivAt (fun u => testFn a L u * deriv (testFn a L) u)
    (deriv (testFn a L) s ^ 2 + a ^ 2 * testFn a L s ^ 2) s := by
  intro a L s
  simp only [deriv_testFn]
  have hs := (Real.hasDerivAt_sinh (a * (s - L))).comp s (hasDerivAt_inner a L s)
  have h := (hasDerivAt_testFn a L s).mul (hs.const_mul a)
  refine h.congr_deriv ?_
  simp only [testFn, warp, Function.comp_apply]
  ring

/-- For `f(s) = C(s − L)`, the integral identity
`∫₀ᴰ ((f′)² + a² f²) ds = f(D) f′(D) − f(0) f′(0)`.
In the second variation along `[0, D]`, the interior term summed over `m` parallel unit
normals is `∫₀ᴰ (m (f′)² − Ric(T, T) f²) ds`. When `Ric(T, T) ≥ −m a²` it is at most `m` times
the integral here, so at most `m [f f′]₀ᴰ`; equality holds in the model. This upper bound is
what turns nonnegativity of the second variation into the hypothesis of `width_bound`. -/
theorem integral_energy : ∀ (a L D : ℝ),
    ∫ s in (0 : ℝ)..D, (deriv (testFn a L) s ^ 2 + a ^ 2 * testFn a L s ^ 2)
      = testFn a L D * deriv (testFn a L) D - testFn a L 0 * deriv (testFn a L) 0 := by
  intro a L D
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_energy a L x)]
  apply Continuous.intervalIntegrable
  simp only [deriv_testFn, testFn, warp]
  fun_prop

/-- At each point the boundary term is `f f′ = b(s − L) f²`, because `f′/f = C′/C`. -/
theorem testFn_mul_deriv (a L s : ℝ) :
    testFn a L s * deriv (testFn a L) s = slope a (s - L) * testFn a L s ^ 2 := by
  have h := (Real.cosh_pos (a * (s - L))).ne'
  simp only [deriv_testFn, testFn, warp, slope, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The width bound of the cosh splitting criterion.

Take `a > 0`, `m > 0`, the test function `f(s) = C(s − L₋)` along a unit-speed segment of
length `D` (written `Lm` for `L₋`, `Lp` for `L₊`), and end-slice mean curvatures `H₋ ≥ m b(L₋)`
(`Hm`) and `H₊ ≥ m b(L₊)` (`Hp`). Suppose the summed second variation is nonnegative. Its
interior term is at most `m [f f′]₀ᴰ` (see `integral_energy`), so this gives the hypothesis
`0 ≤ m [f f′]₀ᴰ − H₋ f(0)² − H₊ f(D)²`.
Since `f(0) f′(0) = −b(L₋) f(0)²`, the starting end contributes `(m b(L₋) − H₋) f(0)² ≤ 0`
(this is where `H₋ ≥ m b(L₋)` is used); since `f(D) f′(D) = b(D − L₋) f(D)²` and `f(D)² > 0`,
what is left gives `m b(D − L₋) ≥ H₊`. With `H₊ ≥ m b(L₊)` and `m > 0`,
`b(D − L₋) ≥ H₊/m ≥ b(L₊)`, and strict monotonicity of `b` (here `a > 0` is used) gives
`D ≥ L₋ + L₊`. The page's sign conditions `L± ≥ 0` and `D > 0` are not needed for this step. -/
theorem width_bound : ∀ {a m Lm Lp D Hm Hp : ℝ}, 0 < a → 0 < m → m * slope a Lm ≤ Hm →
    m * slope a Lp ≤ Hp →
    0 ≤ m * (testFn a Lm D * deriv (testFn a Lm) D - testFn a Lm 0 * deriv (testFn a Lm) 0)
        - Hm * testFn a Lm 0 ^ 2 - Hp * testFn a Lm D ^ 2 →
    Hp / m ≤ slope a (D - Lm) ∧ slope a Lp ≤ Hp / m ∧ Lm + Lp ≤ D := by
  intro a m Lm Lp D Hm Hp ha hm hHm hHp hvar
  rw [testFn_mul_deriv, testFn_mul_deriv, zero_sub, slope_neg] at hvar
  have hf0 : 0 ≤ testFn a Lm 0 ^ 2 := sq_nonneg _
  have hfD : 0 < testFn a Lm D ^ 2 := by
    unfold testFn warp
    positivity
  have key : 0 ≤ (m * slope a (D - Lm) - Hp) * testFn a Lm D ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hHm) hf0]
  have h1 : Hp ≤ m * slope a (D - Lm) := by
    by_contra h
    nlinarith [mul_pos (sub_pos.2 (not_le.1 h)) hfD]
  have h1' : Hp / m ≤ slope a (D - Lm) := by
    rw [div_le_iff₀ hm]
    linarith
  have h2 : slope a Lp ≤ Hp / m := by
    rw [le_div_iff₀ hm]
    linarith
  refine ⟨h1', h2, ?_⟩
  have h3 := (slope_strictMono ha).le_iff_le.1 (h2.trans h1')
  linarith

/-- The distance reading of the width bound. If the width satisfies `D ≥ L₋ + L₊` and a
point `x` has `d(x, Σ₋) + d(x, Σ₊) ≥ D` (written `dm`, `dp`), then the excesses
`t₊ = L₊ − d(x, Σ₊)` and `t₋ = L₋ − d(x, Σ₋)` satisfy `t₊ + t₋ ≤ 0`. -/
theorem width_reading : ∀ {D Lm Lp dm dp : ℝ}, Lm + Lp ≤ D → D ≤ dm + dp →
    (Lp - dp) + (Lm - dm) ≤ 0 := by
  intro D Lm Lp dm dp h1 h2
  linarith

end RicciFlow.Geometry.CoshSplittingWidth
