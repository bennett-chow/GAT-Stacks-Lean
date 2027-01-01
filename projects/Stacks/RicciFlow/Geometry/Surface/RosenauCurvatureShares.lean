/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Two labels for one parallel on the King–Rosenau solution

Source: DG Stacks, *Riemannian geometry → Ricci flow → surfaces → motion*
(`riemannian-geometry/ricci-flow/surfaces/motion.html`, items `#area-latitude`, `#shares`,
`#latitude-metric` and `#velocity`).

Take the King–Rosenau solution with area normalized to `8π` and write `T = 4e^{-t}` for the
ordinary time remaining. Label a parallel of the northern hemisphere by its *area latitude*
`s ∈ [0, 1]`, the fraction of northern area between the equator and the parallel. In this
coordinate the page gives the scalar curvature
`R(T, s) = T cosh(Ts) / sinh T`.
This file checks the closed-form one-variable calculus behind the page. It does not construct
the metric or the flow; the functions below are the page's formulas, taken as given.

* **Curvature share.** `c(T, s) = sinh(Ts) / sinh T` satisfies `∂ₛc = R` and
  `∫₀ˢ R(T, v) dv = c(T, s)` for all `T`; for `T ≠ 0`, `c(T, 0) = 0`, `c(T, 1) = 1`, so
  `∫₀¹ R = 1`.
  For `T > 0` and `0 ≤ s ≤ 1`, `T / sinh T ≤ R ≤ T cosh T / sinh T`, and `R → 1` uniformly on
  `[0, 1]` as `T → 0⁺`.
* **Latitude identity.** If `tanh(Ts/2) = tanh(T/2) tanh(x/2)` then
  `cosh T − cosh(Ts) = sinh²T / (cosh x + cosh T)`, so for `T ≠ 0` the coefficient
  `P = (cosh T − cosh(Ts)) / (T sinh T)` equals `u / T` with `u = sinh T / (cosh x + cosh T)`.
  Also `∂ₛP = −c` for `T ≠ 0`.
* **Speed.** With `T(t) = T₀ e^{−t}`, `T₀ ≠ 0` (so `T′ = −T`), the time derivative of
  `c(T(t), s)` at fixed `s` is `R · (−s + tanh(Ts) / tanh T)`. For `T ≠ 0`,
  `c + P T tanh(Ts) = tanh(Ts) / tanh T`, and for `T > 0`, `0 < s < 1`, strict concavity of
  `tanh` on `[0, ∞)` gives `s tanh T < tanh(Ts)`, so this speed is positive.
* **Disk map.** `r = √(1 − s)` satisfies `1 − r² = s` and `r |dr/ds| = 1/2` for `s < 1`.
  The area label of the parallel with curvature label `c₀` is `s = arsinh(c₀ sinh T) / T`:
  `c(T, s) = c₀` for `T ≠ 0`, and `s ∈ [0, 1]` when `T > 0` and `c₀ ∈ [0, 1]`.

The vector-field interpretation of the speed (`X^s = c − s`, `V^s = −P ∂ₛ log R`, `U^s < 0`)
and the metric formula `g = ds²/P + 4P dφ²` are not proved here.
-/

namespace RicciFlow.Geometry.Surface.RosenauCurvatureShares

open Filter Topology

/-- The scalar curvature of the area-normalized King–Rosenau solution in area latitude `s`,
`R(T, s) = T cosh(Ts) / sinh T`, where `T = 4e^{-t}` is the ordinary time remaining. It is
positive for `T > 0` and even in `s` (not proved here as separate statements); the equator is
`s = 0` and the pole is `s = 1`. -/
noncomputable def scalarCurvature (T s : ℝ) : ℝ :=
  T * Real.cosh (T * s) / Real.sinh T

/-- The curvature share `c(T, s) = sinh(Ts) / sinh T`: the fraction of the northern
scalar curvature `∫ R dμ` lying between the equator and the parallel of area latitude `s`. -/
noncomputable def curvatureShare (T s : ℝ) : ℝ :=
  Real.sinh (T * s) / Real.sinh T

/-- The metric coefficient `P(T, s) = (cosh T − cosh(Ts)) / (T sinh T)` of the page's metric
`g = ds²/P + 4P dφ²` in area latitude. (That it is nonnegative for `T > 0`, `|s| ≤ 1`, and
vanishes at the pole `s = 1` is not proved here.) -/
noncomputable def coefficient (T s : ℝ) : ℝ :=
  (Real.cosh T - Real.cosh (T * s)) / (T * Real.sinh T)

/-- The derivative of `x ↦ T x` is `T`. -/
private lemma hasDerivAt_mul_left (T s : ℝ) : HasDerivAt (fun x => T * x) T s := by
  simpa using (hasDerivAt_id' s).const_mul T

/-- The half-angle identity `tanh²(y/2) = (cosh y − 1)/(cosh y + 1)`. -/
private lemma tanh_half_sq (y : ℝ) :
    Real.tanh (y / 2) ^ 2 = (Real.cosh y - 1) / (Real.cosh y + 1) := by
  have hy : y = 2 * (y / 2) := by ring
  have hc := Real.cosh_sq (y / 2)
  conv_rhs => rw [hy, Real.cosh_two_mul]
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, hc,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `tanh′ x = 1 / cosh² x`. -/
private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [e] at h
  convert h using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]
  ring

/-- `∂ₛc = R`: the slope of the curvature share in area latitude is the scalar curvature.
No hypothesis on `T` is needed (at `T = 0` both sides are `0` by Lean's convention `a / 0 = 0`). -/
theorem hasDerivAt_curvatureShare (T s : ℝ) :
    HasDerivAt (curvatureShare T) (scalarCurvature T s) s := by
  change HasDerivAt (fun x => Real.sinh (T * x) / Real.sinh T) _ s
  have h := ((hasDerivAt_mul_left T s).sinh).div_const (Real.sinh T)
  convert h using 1
  unfold scalarCurvature
  ring

/-- Adding up the strips: `∫₀ˢ R(T, v) dv = c(T, s)` for every `T` and `s`. -/
theorem integral_scalarCurvature (T s : ℝ) :
    (∫ v in (0 : ℝ)..s, scalarCurvature T v) = curvatureShare T s := by
  have hc : Continuous (scalarCurvature T) :=
    ((continuous_const.mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).div_const _ : _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_curvatureShare T x) (hc.intervalIntegrable 0 s)]
  simp [curvatureShare]

/-- The curvature share is `0` at the equator and `1` at the pole (`T ≠ 0` is used so that
`sinh T / sinh T = 1`). -/
theorem curvatureShare_zero_one {T : ℝ} (hT : T ≠ 0) :
    curvatureShare T 0 = 0 ∧ curvatureShare T 1 = 1 := by
  have hsh : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
  refine ⟨by simp [curvatureShare], ?_⟩
  simp only [curvatureShare, mul_one]
  exact div_self hsh

/-- The hemisphere total: `∫₀¹ R(T, v) dv = 1` for `T ≠ 0`. -/
theorem integral_scalarCurvature_zero_one {T : ℝ} (hT : T ≠ 0) :
    (∫ v in (0 : ℝ)..1, scalarCurvature T v) = 1 := by
  rw [integral_scalarCurvature]
  exact (curvatureShare_zero_one hT).2

/-- Two-sided bound on the curvature in the hemisphere: for `T > 0` and `0 ≤ s ≤ 1`,
`T / sinh T ≤ R(T, s) ≤ T cosh T / sinh T`. The hypotheses give `1 ≤ cosh(Ts) ≤ cosh T`
and `sinh T > 0`. -/
theorem scalarCurvature_bounds {T s : ℝ} (hT : 0 < T) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    T / Real.sinh T ≤ scalarCurvature T s ∧
      scalarCurvature T s ≤ T * Real.cosh T / Real.sinh T := by
  have hsh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  have h1 : 1 ≤ Real.cosh (T * s) := Real.one_le_cosh _
  have hTs : T * s ≤ T := mul_le_of_le_one_right hT.le hs1
  have h2 : Real.cosh (T * s) ≤ Real.cosh T := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hT.le hs0), abs_of_pos hT]
    exact hTs
  unfold scalarCurvature
  constructor
  · apply div_le_div_of_nonneg_right _ hsh.le
    exact le_mul_of_one_le_right hT.le h1
  · apply div_le_div_of_nonneg_right _ hsh.le
    exact mul_le_mul_of_nonneg_left h2 hT.le

/-- As `T → 0⁺` the scalar curvature tends to `1` uniformly in the area latitude `s ∈ [0, 1]`:
both bounds of `scalarCurvature_bounds` tend to `1`, since `sinh T / T → 1` and `cosh T → 1`. -/
theorem tendstoUniformlyOn_scalarCurvature :
    TendstoUniformlyOn scalarCurvature (fun _ => 1) (𝓝[>] 0) (Set.Icc 0 1) := by
  have hsl : Tendsto (fun T : ℝ => T⁻¹ * Real.sinh T) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hg : Tendsto (fun T : ℝ => T / Real.sinh T) (𝓝[>] 0) (𝓝 1) := by
    have := hsl.inv₀ one_ne_zero
    rw [inv_one] at this
    refine this.congr fun T => ?_
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  have hcosh : Tendsto Real.cosh (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.cosh_zero] at this
  have hh : Tendsto (fun T : ℝ => T * Real.cosh T / Real.sinh T) (𝓝[>] 0) (𝓝 1) := by
    have := hg.mul hcosh
    rw [mul_one] at this
    refine this.congr fun T => ?_
    rw [mul_div_right_comm]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hg.eventually (Metric.ball_mem_nhds 1 hε),
    hh.eventually (Metric.ball_mem_nhds 1 hε),
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with T h1 h2 hT x hx
  obtain ⟨hl, hu⟩ := scalarCurvature_bounds hT hx.1 hx.2
  rw [Real.dist_eq, abs_lt] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The latitude identity. If the area latitude `s` and the cylinder coordinate `x` are related
by `tanh(Ts/2) = tanh(T/2) tanh(x/2)`, then `cosh T − cosh(Ts) = sinh²T / (cosh x + cosh T)`.
The proof uses `tanh²(y/2) = (cosh y − 1)/(cosh y + 1)` to get
`cosh(Ts) = (cosh T cosh x + 1)/(cosh x + cosh T)`. No sign condition on `T` is needed. -/
theorem cosh_sub_cosh_eq {T s x : ℝ}
    (h : Real.tanh (T * s / 2) = Real.tanh (T / 2) * Real.tanh (x / 2)) :
    Real.cosh T - Real.cosh (T * s) = Real.sinh T ^ 2 / (Real.cosh x + Real.cosh T) := by
  have ha : 0 < Real.cosh T + 1 := by linarith [Real.one_le_cosh T]
  have hb : 0 < Real.cosh x + 1 := by linarith [Real.one_le_cosh x]
  have hC : 0 < Real.cosh (T * s) + 1 := by linarith [Real.one_le_cosh (T * s)]
  have h2 : Real.tanh (T * s / 2) ^ 2 = Real.tanh (T / 2) ^ 2 * Real.tanh (x / 2) ^ 2 := by
    rw [h]; ring
  rw [tanh_half_sq, tanh_half_sq, tanh_half_sq, div_mul_div_comm,
    div_eq_div_iff hC.ne' (mul_pos ha hb).ne'] at h2
  rw [Real.sinh_sq, eq_div_iff (add_pos (Real.cosh_pos x) (Real.cosh_pos T)).ne']
  linear_combination (-1 / 2 : ℝ) * h2

/-- Under the same relation, `P = u / T` with `u = sinh T / (cosh x + cosh T)`, the conformal
factor of the normalized metric `u (dx² + dθ²) / T`; `T ≠ 0` lets us cancel one `sinh T`. -/
theorem coefficient_eq {T s x : ℝ} (hT : T ≠ 0)
    (h : Real.tanh (T * s / 2) = Real.tanh (T / 2) * Real.tanh (x / 2)) :
    coefficient T s = Real.sinh T / (Real.cosh x + Real.cosh T) / T := by
  have hsh : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
  have hd : Real.cosh x + Real.cosh T ≠ 0 := (add_pos (Real.cosh_pos x) (Real.cosh_pos T)).ne'
  unfold coefficient
  rw [cosh_sub_cosh_eq h, div_div, div_div,
    div_eq_div_iff (mul_ne_zero hd (mul_ne_zero hT hsh)) (mul_ne_zero hd hT)]
  ring

/-- `∂ₛP = −c` at fixed time `T ≠ 0`. -/
theorem hasDerivAt_coefficient {T : ℝ} (hT : T ≠ 0) (s : ℝ) :
    HasDerivAt (coefficient T) (-curvatureShare T s) s := by
  change HasDerivAt (fun x => (Real.cosh T - Real.cosh (T * x)) / (T * Real.sinh T)) _ s
  have h := (((hasDerivAt_mul_left T s).cosh).const_sub (Real.cosh T)).div_const
    (T * Real.sinh T)
  convert h using 1
  unfold curvatureShare
  rw [neg_div, mul_comm (Real.sinh (T * s)) T, mul_div_mul_left _ _ hT]

/-- The speed of the curvature share at fixed area latitude. With `T(t) = T₀ e^{−t}` (so
`T′ = −T`, matching `T = 4e^{−t}` when `T₀ = 4`) and `T₀ ≠ 0`,
`∂ₜ c(T(t), s) = R(T, s) · (−s + tanh(Ts) / tanh T)` with `T = T(t)`. -/
theorem hasDerivAt_curvatureShare_time {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (s t : ℝ) :
    HasDerivAt (fun t => curvatureShare (T₀ * Real.exp (-t)) s)
      (scalarCurvature (T₀ * Real.exp (-t)) s *
        (-s + Real.tanh (T₀ * Real.exp (-t) * s) / Real.tanh (T₀ * Real.exp (-t)))) t := by
  set τ := T₀ * Real.exp (-t) with hτdef
  have hτ0 : τ ≠ 0 := mul_ne_zero hT₀ (Real.exp_pos _).ne'
  have hsh : Real.sinh τ ≠ 0 := Real.sinh_ne_zero.mpr hτ0
  have hc1 : Real.cosh τ ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (τ * s) ≠ 0 := (Real.cosh_pos _).ne'
  have hτ : HasDerivAt (fun t => T₀ * Real.exp (-t)) (T₀ * (Real.exp (-t) * -1)) t :=
    ((hasDerivAt_neg t).exp).const_mul T₀
  have hnum := (hτ.mul_const s).sinh
  have hden := hτ.sinh
  have hdiv := hnum.div hden (by simpa [← hτdef] using hsh)
  change HasDerivAt (fun t => Real.sinh (T₀ * Real.exp (-t) * s) / Real.sinh (T₀ * Real.exp (-t)))
    _ t
  convert hdiv using 1
  simp only [← hτdef]
  unfold scalarCurvature
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- The algebraic identity `c + P T tanh(Ts) = tanh(Ts) / tanh T` for `T ≠ 0`, used on the page
to recompute the speed along the moving boundary. -/
theorem curvatureShare_add_coefficient {T : ℝ} (hT : T ≠ 0) (s : ℝ) :
    curvatureShare T s + coefficient T s * T * Real.tanh (T * s)
      = Real.tanh (T * s) / Real.tanh T := by
  have hsh : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
  have hc1 : Real.cosh T ≠ 0 := (Real.cosh_pos _).ne'
  have hc2 : Real.cosh (T * s) ≠ 0 := (Real.cosh_pos _).ne'
  unfold curvatureShare coefficient
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- Strict concavity of `tanh` on `[0, ∞)`, applied between `0` and `T`: for `T > 0` and
`0 < s < 1`, `s tanh T < tanh(Ts)`. Both bounds on `s` are needed: equality holds at `s = 0`
and `s = 1`, and the inequality reverses for `s > 1`. -/
theorem mul_tanh_lt_tanh {T s : ℝ} (hT : 0 < T) (hs0 : 0 < s) (hs1 : s < 1) :
    s * Real.tanh T < Real.tanh (T * s) := by
  have hd : deriv Real.tanh = fun x => 1 / Real.cosh x ^ 2 :=
    funext fun x => (hasDerivAt_tanh x).deriv
  have hanti : StrictAntiOn (deriv Real.tanh) (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici, hd]
    intro a ha b hb hab
    have ha' : (0 : ℝ) < a := ha
    have hcosh : Real.cosh a < Real.cosh b := by
      rw [Real.cosh_lt_cosh, abs_of_pos ha', abs_of_pos (ha'.trans hab)]
      exact hab
    exact one_div_lt_one_div_of_lt (pow_pos (Real.cosh_pos a) 2)
      (pow_lt_pow_left₀ hcosh (Real.cosh_pos a).le two_ne_zero)
  have hconc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.tanh :=
    hanti.strictConcaveOn_of_deriv (convex_Ici 0)
      (fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt)
  have := hconc.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT.le) hT.ne
    (by linarith : (0 : ℝ) < 1 - s) hs0 (by ring)
  simp only [smul_eq_mul, Real.tanh_zero, mul_zero, zero_add] at this
  rwa [mul_comm T s]

/-- The speed is positive strictly between the equator and the pole: for `T > 0` and
`0 < s < 1`, `0 < R(T, s) · (−s + tanh(Ts) / tanh T)`. Here `R > 0` and `tanh T > 0` use
`T > 0`, and the second factor is positive by `mul_tanh_lt_tanh`. -/
theorem speed_pos {T s : ℝ} (hT : 0 < T) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < scalarCurvature T s * (-s + Real.tanh (T * s) / Real.tanh T) := by
  have hsh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  have hR : 0 < scalarCurvature T s := div_pos (mul_pos hT (Real.cosh_pos _)) hsh
  have ht : 0 < Real.tanh T := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos hsh (Real.cosh_pos _)
  have := (lt_div_iff₀ ht).mpr (mul_tanh_lt_tanh hT hs0 hs1)
  exact mul_pos hR (by linarith)

/-- The disk map preserving area fractions, `r = √(1 − s)`: `1 − r² = s`, and for `s < 1`
the derivative is `dr/ds = −1 / (2√(1 − s))` and `r |dr/ds| = 1/2`, so
`r |dr| dφ = ½ ds dφ = ¼ dA` with `dA = 2 ds dφ` the area element of the page's metric. The
hemisphere has area `4π` and the unit disk area `π`, so the normalized measures agree. The
geometric range is `0 ≤ s ≤ 1`; the derivative formula needs `s < 1`. -/
theorem diskMap {s : ℝ} (hs : s < 1) :
    1 - Real.sqrt (1 - s) ^ 2 = s ∧
      HasDerivAt (fun s => Real.sqrt (1 - s)) (-1 / (2 * Real.sqrt (1 - s))) s ∧
      Real.sqrt (1 - s) * |-1 / (2 * Real.sqrt (1 - s))| = 1 / 2 := by
  have h1 : 0 < 1 - s := by linarith
  have hr : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sq_sqrt h1.le]
    ring
  · exact ((hasDerivAt_id' s).const_sub 1).sqrt h1.ne'
  · rw [neg_div, abs_neg, abs_of_pos (by positivity), mul_one_div,
      div_eq_iff (by positivity)]
    ring

/-- The area label of the parallel carrying curvature label `c₀`:
`c(T, arsinh(c₀ sinh T) / T) = c₀` for `T ≠ 0` and every real `c₀`. -/
theorem curvatureShare_areaLabel {T : ℝ} (hT : T ≠ 0) (c₀ : ℝ) :
    curvatureShare T (Real.arsinh (c₀ * Real.sinh T) / T) = c₀ := by
  have hsh : Real.sinh T ≠ 0 := Real.sinh_ne_zero.mpr hT
  unfold curvatureShare
  rw [mul_div_cancel₀ _ hT, Real.sinh_arsinh, mul_div_assoc, div_self hsh, mul_one]

/-- For `T > 0` and `c₀ ∈ [0, 1]`, the area label `arsinh(c₀ sinh T) / T` lies in `[0, 1]`
(monotonicity of `arsinh`, with `arsinh (sinh T) = T`). -/
theorem areaLabel_mem_Icc {T c₀ : ℝ} (hT : 0 < T) (h0 : 0 ≤ c₀) (h1 : c₀ ≤ 1) :
    Real.arsinh (c₀ * Real.sinh T) / T ∈ Set.Icc 0 1 := by
  have hsh : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  constructor
  · exact div_nonneg (Real.arsinh_nonneg_iff.mpr (mul_nonneg h0 hsh.le)) hT.le
  · rw [div_le_one₀ hT]
    calc Real.arsinh (c₀ * Real.sinh T) ≤ Real.arsinh (Real.sinh T) :=
          Real.arsinh_le_arsinh.mpr (mul_le_of_le_one_left hsh.le h1)
      _ = T := Real.arsinh_sinh T

end RicciFlow.Geometry.Surface.RosenauCurvatureShares
