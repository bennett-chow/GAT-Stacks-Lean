/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Prod

/-! # Zero volume of a boundary slice: the analytic steps

Source: Mean Curvature Flow · Singularities · Fattening, "Zero volume of every boundary
slice" (`mean-curvature-flow/singularities/fattening/thin.html`, sections `#average`,
`#gaussian`, `#clearing` and `#unique`).

Throughout, `ℝ³` is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure `volume`, and `μ` is a
finite Borel measure on `ℝ³` (on the page, the Brakke measure `μ_{t-r²}` of total mass at most
`C`). For a length `r > 0` the page's Gaussian density with surface normalization is
`G_r(x) = (4πr²)⁻¹ ∫ exp(-|y - x|² / (4r²)) dμ(y)`.

What is proved here.

* `gaussian_center_integral`: for every `y`, the center integral
  `J_r(y) = ∫_{ℝ³} exp(-|x - y|² / (4r²)) dx` equals `(4πr²)^{3/2}`.
* `gaussian_factor_div`: `(4πr²)^{3/2} / (4πr²) = 2√π r`. The Gaussian is normalized for a
  two-dimensional surface, so integrating in the three-dimensional center leaves one length.
* `volume_le_of_density` (`#average`): if `W` is measurable and `1 ≤ G_r(x)` at every `x ∈ W`,
  then `L³(W) ≤ 2√π r μ(ℝ³)`. The proof integrates the pointwise bound over all centers and
  exchanges the two integrals by Tonelli's theorem (everything is nonnegative).
* `volume_eq_zero_of_density`: if the same lower bound holds for a sequence `r_n > 0` with
  `r_n → 0`, then `L³(W) = 0` and `W` has empty interior (every open ball has positive volume).
* `clearing_density_le`, `clearing_identity`, `clearing_tendsto`, `clearing_density_lt_one`
  (`#clearing`): if `μ(B_{2r}(x)) = 0` and `μ(ℝ³) ≤ C`, then for `h > 0` and every
  `y ∈ B_r(x)` the density at `y` with lag `h` is at most `C / (4πh) · exp(-r² / (4h))`; this
  equals `(C / (πr²)) v e^{-v}` with `v = r² / (4h)`, tends to `0` as `h ↓ 0`, and so is `< 1`
  for all `h ∈ (0, δ)` with some `δ > 0`. Hence no point of `B_r(x)` can carry density at
  least one at those times.
* `sign_step`, `hasDerivAt_exp_neg_mul`, `scaled_deriv_neg` (`#unique`): at a positive
  spatial maximum of `w` solving `w_t = a^{ij} w_{ij} + b^i w_i + c w`, with the one-dimensional
  stand-ins `a ≥ 0` for the leading coefficient, `H ≤ 0` for the Hessian, gradient `0` and
  `c < C`, the function `e^{-Ct} w` has strictly negative time derivative.

Not proved here: the density lower bound `1 ≤ G_r(x)` itself (it comes from Brakke flow
monotonicity and the closed spacetime support, `#density` and `#support`), the uniform mass
bound, the derivation of the linear equation for the difference of two graphs, and the
maximum-principle argument that uses the sign step. In `clearing_identity` the value `h = 0`
is a junk value of Lean's division (`C / 0 = 0`), which is why the clearing statements are
stated for `h > 0` and along `𝓝[>] 0`; the page likewise excludes `h = 0`.
-/

namespace RicciFlow.MeanCurvatureFlow.ThinSliceCenterAverage

open MeasureTheory Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Gaussian center integral in three dimensions: for `r > 0` and every point `y`,
`∫_{ℝ³} exp(-|x - y|² / (4r²)) dx = (4πr²)^{3/2}`.
Translate by `y`, then apply the Gaussian integral `∫ exp(-b|x|²) dx = (π/b)^{3/2}` with
`b = 1/(4r²)`; the hypothesis `r > 0` makes `b` positive. -/
theorem gaussian_center_integral {r : ℝ} (hr : 0 < r) (y : ℝ³) :
    (∫ x : ℝ³, Real.exp (-‖x - y‖ ^ 2 / (4 * r ^ 2))) =
      (4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ) := by
  have hb : 0 < 1 / (4 * r ^ 2) := by positivity
  have h1 : (fun x : ℝ³ => Real.exp (-‖x - y‖ ^ 2 / (4 * r ^ 2))) =
      fun x => Real.exp (-(1 / (4 * r ^ 2)) * ‖x - y‖ ^ 2) := by
    funext x; congr 1; ring
  have h2 : Real.pi / (1 / (4 * r ^ 2)) = 4 * Real.pi * r ^ 2 := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [h1, integral_sub_right_eq_self
    (fun z : ℝ³ => Real.exp (-(1 / (4 * r ^ 2)) * ‖z‖ ^ 2)) y,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin, h2]
  norm_num

/-- The leftover length factor: for `r > 0`, `(4πr²)^{3/2} / (4πr²) = 2√π r`.
The left side is `√(4πr²)`, and `4πr² = (2√π r)²` with `2√π r ≥ 0` because `r > 0`. -/
theorem gaussian_factor_div {r : ℝ} (hr : 0 < r) :
    (4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ) / (4 * Real.pi * r ^ 2) =
      2 * Real.sqrt Real.pi * r := by
  have ha : 0 < 4 * Real.pi * r ^ 2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hr 2)
  have hsq : 4 * Real.pi * r ^ 2 = (2 * Real.sqrt Real.pi * r) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  have hnn : 0 ≤ 2 * Real.sqrt Real.pi * r :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr.le
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    mul_div_cancel_left₀ _ ha.ne', ← Real.sqrt_eq_rpow, hsq, Real.sqrt_sq hnn]

/-- The Gaussian kernel `z ↦ exp(-|z - y|² / s)` with `s ≥ 0` is integrable for a finite
measure: it is continuous and bounded by `1` (the exponent is `≤ 0` because `s ≥ 0`). -/
theorem integrable_gaussian_kernel (μ : Measure ℝ³) [IsFiniteMeasure μ] (y : ℝ³) {s : ℝ}
    (hs : 0 ≤ s) : Integrable (fun z => Real.exp (-‖z - y‖ ^ 2 / s)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_div,
    neg_nonpos]
  exact div_nonneg (sq_nonneg _) hs

/-- Center averaging (`#average`, `#gaussian`). Let `μ` be a finite measure on `ℝ³`, `r > 0`,
and `W ⊆ ℝ³` measurable. If at every `x ∈ W` the surface-normalized Gaussian density
`G_r(x) = (4πr²)⁻¹ ∫ exp(-|y - x|² / (4r²)) dμ(y)` is at least `1`, then
`L³(W) ≤ 2√π r μ(ℝ³)`.
Proof: `L³(W) = ∫ 1_W ≤ ∫ G_r(x) dx`; Tonelli exchanges the integrals, the inner integral is
`(4πr²)^{3/2}` by `gaussian_center_integral`, and `(4πr²)^{3/2}/(4πr²) = 2√π r` by
`gaussian_factor_div`. Positivity of `r` is used in both of these. -/
theorem volume_le_of_density (μ : Measure ℝ³) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    {W : Set ℝ³} (hW : MeasurableSet W)
    (hG : ∀ x ∈ W, 1 ≤ 1 / (4 * Real.pi * r ^ 2) *
      (∫ y, Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2)) ∂μ)) :
    volume W ≤ ENNReal.ofReal (2 * Real.sqrt Real.pi * r * (μ Set.univ).toReal) := by
  have ha : 0 < 4 * Real.pi * r ^ 2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hr 2)
  have hc0 : 0 ≤ 1 / (4 * Real.pi * r ^ 2) := (one_div_pos.mpr ha).le
  have hs : (0 : ℝ) ≤ 4 * r ^ 2 := by positivity
  have hcont : Continuous (fun p : ℝ³ × ℝ³ => Real.exp (-‖p.2 - p.1‖ ^ 2 / (4 * r ^ 2))) := by
    fun_prop
  have hJ : ∀ y : ℝ³, (∫ x : ℝ³, Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2))) =
      (4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ) := by
    intro y
    simp_rw [norm_sub_rev y]
    exact gaussian_center_integral hr y
  have hJpos : 0 < (4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha _
  have hJlin : ∀ y : ℝ³,
      (∫⁻ x : ℝ³, ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2)))) =
        ENNReal.ofReal ((4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ)) := by
    intro y
    rw [← hJ y]
    exact (ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [hJ y]; exact hJpos.ne'))
      (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
  calc volume W = ∫⁻ x, W.indicator 1 x := (lintegral_indicator_one hW).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (1 / (4 * Real.pi * r ^ 2)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2))) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ W
        · rw [Set.indicator_of_mem hx, Pi.one_apply,
            ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_kernel μ x hs)
              (ae_of_all _ fun y => (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hG x hx)
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
    _ = ENNReal.ofReal (1 / (4 * Real.pi * r ^ 2)) *
          ∫⁻ y, (∫⁻ x : ℝ³, ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2)))) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap
            (f := fun x y => ENNReal.ofReal (Real.exp (-‖y - x‖ ^ 2 / (4 * r ^ 2))))
            (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable]
    _ = ENNReal.ofReal (1 / (4 * Real.pi * r ^ 2)) *
          (ENNReal.ofReal ((4 * Real.pi * r ^ 2) ^ (3 / 2 : ℝ)) * μ Set.univ) := by
        simp_rw [hJlin, lintegral_const]
    _ = ENNReal.ofReal (2 * Real.sqrt Real.pi * r * (μ Set.univ).toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (mul_nonneg hc0 hJpos.le),
          one_div_mul_eq_div, gaussian_factor_div hr]

/-- Zero volume and empty interior (`#gaussian`, last step). Let `μ` be a finite measure on
`ℝ³` and `W` measurable. If for a sequence `r_n > 0` with `r_n → 0` the density lower bound
`1 ≤ G_{r_n}(x)` holds at every `x ∈ W`, then `L³(W) = 0` and the interior of `W` is empty.
The bound `L³(W) ≤ 2√π r_n μ(ℝ³)` of `volume_le_of_density` tends to zero; an interior point
would give a ball of positive volume inside `W`. -/
theorem volume_eq_zero_of_density (μ : Measure ℝ³) [IsFiniteMeasure μ] {W : Set ℝ³}
    (hW : MeasurableSet W) {rs : ℕ → ℝ} (hpos : ∀ n, 0 < rs n)
    (hlim : Tendsto rs atTop (𝓝 0))
    (hG : ∀ n, ∀ x ∈ W, 1 ≤ 1 / (4 * Real.pi * rs n ^ 2) *
      (∫ y, Real.exp (-‖y - x‖ ^ 2 / (4 * rs n ^ 2)) ∂μ)) :
    volume W = 0 ∧ interior W = ∅ := by
  have hvol : volume W = 0 := by
    have hreal := (hlim.const_mul (2 * Real.sqrt Real.pi)).mul_const (μ Set.univ).toReal
    rw [mul_zero, zero_mul] at hreal
    have ht := ENNReal.tendsto_ofReal hreal
    rw [ENNReal.ofReal_zero] at ht
    exact le_antisymm
      (ge_of_tendsto' ht fun n => volume_le_of_density μ (hpos n) hW (hG n)) zero_le
  refine ⟨hvol, ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have h1 : volume (Metric.ball x ε) ≤ volume W :=
    measure_mono (hball.trans interior_subset)
  have h2 := Metric.measure_ball_pos volume x hε
  rw [hvol] at h1
  exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl 0)

/-- Distance step of `#clearing`: if `|z - x| ≥ 2r` and `|y - x| < r` then `|z - y| > r`,
by the triangle inequality `|z - x| ≤ |z - y| + |y - x|`. -/
theorem lt_norm_sub_of_far {F : Type*} [SeminormedAddCommGroup F] {x y z : F} {r : ℝ}
    (hz : 2 * r ≤ ‖z - x‖) (hy : ‖y - x‖ < r) : r < ‖z - y‖ := by
  have := dist_triangle z y x
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at this
  linarith

/-- The clearing bound (`#clearing`). Let `μ` be a finite measure on `ℝ³` with
`μ(B_{2r}(x)) = 0` and `μ(ℝ³) ≤ C`, and let `h > 0`. For every `y ∈ B_r(x)`,
`(4πh)⁻¹ ∫ exp(-|z - y|² / (4h)) dμ(z) ≤ C / (4πh) · exp(-r² / (4h))`.
For `μ`-almost every `z` we have `|z - x| ≥ 2r`, hence `|z - y| > r` and the integrand is at
most `exp(-r²/(4h))` (this monotonicity uses `h > 0`); the mass bound `C` finishes. -/
theorem clearing_density_le (μ : Measure ℝ³) [IsFiniteMeasure μ] {x : ℝ³} {r h C : ℝ}
    (hh : 0 < h) (hball : μ (Metric.ball x (2 * r)) = 0) (hC : (μ Set.univ).toReal ≤ C) :
    ∀ y ∈ Metric.ball x r,
      1 / (4 * Real.pi * h) * (∫ z, Real.exp (-‖z - y‖ ^ 2 / (4 * h)) ∂μ) ≤
        C / (4 * Real.pi * h) * Real.exp (-r ^ 2 / (4 * h)) := by
  intro y hy
  have hy' : ‖y - x‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hy'
  have h4 : (0 : ℝ) < 4 * h := by linarith
  have hae : ∀ᵐ z ∂μ, Real.exp (-‖z - y‖ ^ 2 / (4 * h)) ≤ Real.exp (-r ^ 2 / (4 * h)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hball] with z hz
    have hz' : 2 * r ≤ ‖z - x‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
      exact hz
    have hzy : r < ‖z - y‖ := lt_norm_sub_of_far hz' hy'
    have hsq : r ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith
    rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h4]
    linarith
  have hmono := integral_mono_ae (integrable_gaussian_kernel μ y h4.le) (integrable_const _) hae
  rw [integral_const, smul_eq_mul] at hmono
  have hC' : μ.real Set.univ ≤ C := hC
  have he : 0 < Real.exp (-r ^ 2 / (4 * h)) := Real.exp_pos _
  have hk : 0 < 1 / (4 * Real.pi * h) := by
    have := Real.pi_pos
    positivity
  calc 1 / (4 * Real.pi * h) * (∫ z, Real.exp (-‖z - y‖ ^ 2 / (4 * h)) ∂μ)
      ≤ 1 / (4 * Real.pi * h) * (μ.real Set.univ * Real.exp (-r ^ 2 / (4 * h))) :=
        mul_le_mul_of_nonneg_left hmono hk.le
    _ ≤ 1 / (4 * Real.pi * h) * (C * Real.exp (-r ^ 2 / (4 * h))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' he.le) hk.le
    _ = C / (4 * Real.pi * h) * Real.exp (-r ^ 2 / (4 * h)) := by ring

/-- The page's rewriting of the clearing bound: for `r ≠ 0` and every `h`,
`C / (4πh) · exp(-r²/(4h)) = (C / (πr²)) · v · exp(-v)` with `v = r² / (4h)`.
At `h = 0` both sides are Lean's junk value `0`. -/
theorem clearing_identity (C : ℝ) {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    C / (4 * Real.pi * h) * Real.exp (-r ^ 2 / (4 * h)) =
      C / (Real.pi * r ^ 2) * (r ^ 2 / (4 * h)) * Real.exp (-(r ^ 2 / (4 * h))) := by
  rw [neg_div]
  congr 1
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hπ := Real.pi_ne_zero
    field_simp

/-- The clearing bound tends to zero: for `r ≠ 0`,
`C / (4πh) · exp(-r²/(4h)) → 0` as `h ↓ 0`. Indeed `v = r²/(4h) → ∞` and `v e^{-v} → 0`. -/
theorem clearing_tendsto (C : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun h : ℝ => C / (4 * Real.pi * h) * Real.exp (-r ^ 2 / (4 * h)))
      (𝓝[>] 0) (𝓝 0) := by
  have hr2 : 0 < r ^ 2 / 4 := by positivity
  have hv : Tendsto (fun h : ℝ => r ^ 2 / (4 * h)) (𝓝[>] 0) atTop := by
    refine ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hr2).congr fun h => ?_
    ring
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hv).const_mul
    (C / (Real.pi * r ^ 2))
  rw [mul_zero] at hlim
  refine hlim.congr fun h => ?_
  rw [clearing_identity C hr h]
  simp only [Function.comp_apply, pow_one]
  ring

/-- An empty later ball (`#clearing`). Let `μ` be a finite measure on `ℝ³` with
`μ(B_{2r}(x)) = 0` and `μ(ℝ³) ≤ C`, where `r > 0`. There is `δ > 0` such that for every
`h ∈ (0, δ)` and every `y ∈ B_r(x)` the Gaussian density with lag `h`,
`(4πh)⁻¹ ∫ exp(-|z - y|²/(4h)) dμ(z)`, is strictly less than `1`. Combines
`clearing_density_le` with `clearing_tendsto`. -/
theorem clearing_density_lt_one (μ : Measure ℝ³) [IsFiniteMeasure μ] {x : ℝ³} {r C : ℝ}
    (hr : 0 < r) (hball : μ (Metric.ball x (2 * r)) = 0) (hC : (μ Set.univ).toReal ≤ C) :
    ∃ δ > 0, ∀ h ∈ Set.Ioo 0 δ, ∀ y ∈ Metric.ball x r,
      1 / (4 * Real.pi * h) * (∫ z, Real.exp (-‖z - y‖ ^ 2 / (4 * h)) ∂μ) < 1 := by
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      C / (4 * Real.pi * h) * Real.exp (-r ^ 2 / (4 * h)) < 1 :=
    (clearing_tendsto C hr.ne').eventually (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ, hδ, fun h hh y hy => ?_⟩
  exact lt_of_le_of_lt (clearing_density_le μ hh.1 hball hC y hy) (hsub hh)

/-- The sign step of `#unique`: with `a ≥ 0` (leading coefficient), `H ≤ 0` (Hessian at a
maximum), gradient `0`, `w > 0` and `c < C`,
`a H + b · 0 + c w - C w < 0`. This is the time derivative of `e^{-Ct} w` at a positive
spatial maximum, divided by `e^{-Ct}`. Strictness uses `c < C` and `w > 0`. -/
theorem sign_step {a H b c C w : ℝ} (ha : 0 ≤ a) (hH : H ≤ 0) (hw : 0 < w) (hc : c < C) :
    a * H + b * 0 + c * w - C * w < 0 := by
  have h1 : a * H ≤ 0 := mul_nonpos_iff.mpr (Or.inl ⟨ha, hH⟩)
  have h2 : (c - C) * w < 0 := mul_neg_of_neg_of_pos (by linarith) hw
  have h3 : a * H + b * 0 + c * w - C * w = a * H + (c - C) * w := by ring
  rw [h3]
  linarith

/-- Derivative of the damped function: if `w` has derivative `w'` at `t`, then
`s ↦ e^{-Cs} w(s)` has derivative `e^{-Ct} (w' - C w(t))` at `t` (product rule). -/
theorem hasDerivAt_exp_neg_mul {w : ℝ → ℝ} {w' t : ℝ} (C : ℝ) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Real.exp (-C * s) * w s) (Real.exp (-C * t) * (w' - C * w t)) t := by
  have he : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * (-C * 1)) t :=
    ((hasDerivAt_id t).const_mul (-C)).exp
  convert he.mul hw using 1
  ring

/-- Strictly negative derivative at a positive maximum (`#unique`): if `w` satisfies
`w'(t) = a H + b · 0 + c w(t)` with `a ≥ 0`, `H ≤ 0`, `w(t) > 0` and `c < C`, then
`s ↦ e^{-Cs} w(s)` has a strictly negative derivative at `t`. -/
theorem scaled_deriv_neg {w : ℝ → ℝ} {t a H b c C : ℝ}
    (hw : HasDerivAt w (a * H + b * 0 + c * w t) t) (ha : 0 ≤ a) (hH : H ≤ 0)
    (hpos : 0 < w t) (hc : c < C) :
    ∃ d < 0, HasDerivAt (fun s => Real.exp (-C * s) * w s) d t :=
  ⟨_, mul_neg_of_pos_of_neg (Real.exp_pos _) (sign_step ha hH hpos hc),
    hasDerivAt_exp_neg_mul C hw⟩

end RicciFlow.MeanCurvatureFlow.ThinSliceCenterAverage
