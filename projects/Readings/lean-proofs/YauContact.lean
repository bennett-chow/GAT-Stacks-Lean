/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # The contact estimate in Yau's gradient estimate

Source: Geometric Analysis, *Harmonic functions*, lesson "The Cheng–Yau estimate and Yau's
Liouville theorem" (`harmonic-functions/yau.html`, sections `#calculation` and `#constant`).

**Setting.** Let `u > 0` be harmonic on a ball `B_R(p)` in a complete manifold `Mⁿ` with
`Ric ≥ 0`. Put `f = log u` and `F = |∇f|²` (the squared relative slope). Fix `0 < L < R`.
Let `x` be a point where the weighted quantity `H = (L² - r²)² F` attains a positive maximum,
and let `w = L² - q` be the smooth lower barrier for `L² - r²` at `x`, so that `w² F` also has a
local maximum at `x`. This file treats only what happens *at the point `x`*; there all the
geometric data are real numbers and vectors in the tangent space `V = TₓM`:

* `F > 0`, `w > 0`, `w ≤ L²` (the barrier is at most `L²`);
* `∇f = gf` with `‖gf‖² = F`;
* first derivative test for `2 log w + log F`: `∇F = -(2F/w) ∇w`;
* second derivative test for `2 log w + log F`, already simplified with the first test:
  `ΔF/F + 2Δw/w - 6|∇w|²/w² ≤ 0`;
* the Bochner inequality for `log u`: `ΔF + 2⟨∇f, ∇F⟩ ≥ (2/n) F²`;
* the barrier bounds from Laplacian comparison: `|∇w| ≤ 2L` and `Δw ≥ -2n`.

Write `Y = w √F`, so `Y² = H(x)`. The page's algebra at `x` is:

1. `contact_inequality`: `(2/n) Y² ≤ -2 w Δw + 6 |∇w|² + 4 Y |∇w|`.
   Divide the Bochner inequality by `F`, substitute the first test, and apply Cauchy–Schwarz to
   the mixed term `(4/w)⟨∇f, ∇w⟩ ≥ -(4/w) √F |∇w|`. Then add the second test and multiply by
   `w²`.
2. `contact_quadratic`: with the barrier bounds, `2 Y² ≤ (4n² + 24n) L² + 8 n L Y`. This is the
   page's `(2/n) Y² ≤ (4n + 24) L² + 8 L Y` multiplied by `n`, which is the hypothesis of the
   published `RicciFlow.DirichletEstimates.cutoff_bound` (with `R = L`).
3. `yau_contact_bound`: completing the square, `Y ≤ 7 n L`.
4. `center_slope_bound`: if `L² |∇ log u|(p) ≤ Y` (which is `H(p) ≤ H(x)` after taking square
   roots), then `|∇ log u|(p) ≤ 7n/L`.

The derivation of the two derivative tests from the maximum, the Bochner formula, and the
barrier bounds are geometric inputs on the page; here they are hypotheses about the numbers at
`x`. The positivity `L > 0` is not assumed: it follows from `0 < w ≤ L²` and `‖∇w‖ ≤ 2L`.
-/

namespace RicciFlow.Analysis.YauContact

/-- **Completing the square.** If `n ≥ 1`, `R > 0` and `2Y² ≤ (4n² + 24n)R² + 8nRY`, then
`Y ≤ 7nR`. This restates the published `RicciFlow.DirichletEstimates.cutoff_bound`
(ricciflow.org, `harmonic-functions/DirichletEstimates.lean`) with the same proof, since that
file is not a dependency of this repository. The idea: `8nRY ≤ Y² + 16n²R²` from
`(Y - 4nR)² ≥ 0`, so `Y² ≤ (20n² + 24n)R² ≤ 44n²R² ≤ (7nR)²`; the step `24n ≤ 24n²` uses
`n ≥ 1`. -/
theorem quadratic_seven_bound {n R Y : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    (h : 2 * Y ^ 2 ≤ (4 * n ^ 2 + 24 * n) * R ^ 2 + 8 * n * R * Y) :
    Y ≤ 7 * n * R := by
  have hdim : 0 ≤ n ^ 2 - n := by nlinarith
  have hY : Y ^ 2 ≤ (7 * n * R) ^ 2 := by
    nlinarith [sq_nonneg (Y - 4 * n * R), mul_nonneg hdim (sq_nonneg R), sq_nonneg (n * R)]
  have hnr : 0 ≤ 7 * n * R := by positivity
  nlinarith

/-- **The mixed term.** With the first derivative test `∇F = -(2F/w)∇w` and `‖∇f‖² = F`,
the mixed term of the Bochner inequality is bounded above by Cauchy–Schwarz:
`2⟨∇f, ∇F⟩ = -(4F/w)⟨∇f, ∇w⟩ ≤ (4F/w) √F ‖∇w‖`. Here `w > 0` and `F > 0` fix the sign of
the factor `2F/w`. -/
theorem mixed_term_upper {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F w : ℝ} {gf gw gF : V} (hF : 0 < F) (hw : 0 < w) (hgf : ‖gf‖ ^ 2 = F)
    (hfirst : gF = -(2 * F / w) • gw) :
    2 * inner ℝ gf gF ≤ 4 * F / w * (Real.sqrt F * ‖gw‖) := by
  have hnorm : ‖gf‖ = Real.sqrt F := by rw [← hgf, Real.sqrt_sq (norm_nonneg _)]
  have hcs : -(Real.sqrt F * ‖gw‖) ≤ inner ℝ gf gw := by
    have := abs_real_inner_le_norm gf gw
    rw [hnorm] at this
    exact (abs_le.mp this).1
  have hc : 0 ≤ 2 * F / w := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hc
  rw [hfirst, real_inner_smul_right]
  linear_combination 2 * hmul

/-- **The inequality at the maximum** (page `yau.html#calculation`). At the contact point,
with `F = |∇ log u|² > 0`, barrier value `w > 0` and `Y = w √F`,
`(2/n) Y² ≤ -2 w Δw + 6 |∇w|² + 4 Y |∇w|`.

Inputs used: `‖gf‖² = F` and the first derivative test `gF = -(2F/w) gw` bound the mixed term
(`mixed_term_upper`); the Bochner inequality `(2/n)F² ≤ ΔF + 2⟨gf, gF⟩` gives the quadratic
term; the second derivative test `ΔF/F + 2Δw/w - 6|gw|²/w² ≤ 0` removes `ΔF`. The algebra
works for any coefficient in place of `2/n`, so the hypothesis `n > 0` (the dimension) is
recorded for the page's setting but not used in this step. -/
theorem contact_inequality {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n F w ΔF Δw : ℝ} {gf gw gF : V} (_hn : 0 < n) (hF : 0 < F) (hw : 0 < w)
    (hgf : ‖gf‖ ^ 2 = F) (hfirst : gF = -(2 * F / w) • gw)
    (hsecond : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 ≤ 0)
    (hboch : 2 / n * F ^ 2 ≤ ΔF + 2 * inner ℝ gf gF) :
    2 / n * (w * Real.sqrt F) ^ 2 ≤
      -2 * w * Δw + 6 * ‖gw‖ ^ 2 + 4 * (w * Real.sqrt F) * ‖gw‖ := by
  have hsq : Real.sqrt F ^ 2 = F := Real.sq_sqrt hF.le
  have hmix := mixed_term_upper hF hw hgf hfirst
  -- Clear denominators in the second derivative test: multiply by `F w² > 0`.
  have h2 : ΔF * w ^ 2 + 2 * Δw * w * F - 6 * ‖gw‖ ^ 2 * F ≤ 0 := by
    have hFw : 0 < F * w ^ 2 := by positivity
    have heq : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 =
        (ΔF * w ^ 2 + 2 * Δw * w * F - 6 * ‖gw‖ ^ 2 * F) / (F * w ^ 2) := by
      field_simp
    rw [heq, div_le_iff₀ hFw, zero_mul] at hsecond
    exact hsecond
  -- Bochner with the mixed term, multiplied by `w²`.
  have h1 : 2 / n * F ^ 2 * w ^ 2 ≤ ΔF * w ^ 2 + 4 * F * w * (Real.sqrt F * ‖gw‖) := by
    have hb : 2 / n * F ^ 2 ≤ ΔF + 4 * F / w * (Real.sqrt F * ‖gw‖) := by linarith
    have := mul_le_mul_of_nonneg_right hb (sq_nonneg w)
    have hw' : w ≠ 0 := hw.ne'
    calc 2 / n * F ^ 2 * w ^ 2 ≤ (ΔF + 4 * F / w * (Real.sqrt F * ‖gw‖)) * w ^ 2 := this
      _ = ΔF * w ^ 2 + 4 * F * w * (Real.sqrt F * ‖gw‖) := by field_simp
  -- Multiply the goal by `F > 0` and combine.
  refine le_of_mul_le_mul_right ?_ hF
  have hY : (w * Real.sqrt F) ^ 2 = w ^ 2 * F := by rw [mul_pow, hsq]
  rw [hY]
  linear_combination h1 + h2

/-- **The quadratic inequality for `Y = w√F`** (page `yau.html#calculation`). Adding the
barrier bounds to `contact_inequality`: `-2wΔw ≤ 4nL²` uses `Δw ≥ -2n` and `0 < w ≤ L²`;
`6|∇w|² ≤ 24L²` and `4Y|∇w| ≤ 8LY` use `|∇w| ≤ 2L` and `Y ≥ 0`. After multiplication by
`n > 0` this is exactly the hypothesis of `RicciFlow.DirichletEstimates.cutoff_bound`
with `R = L`. -/
theorem contact_quadratic {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n L F w ΔF Δw : ℝ} {gf gw gF : V} (hn : 0 < n) (hF : 0 < F) (hw : 0 < w)
    (hwL : w ≤ L ^ 2) (hgf : ‖gf‖ ^ 2 = F) (hfirst : gF = -(2 * F / w) • gw)
    (hsecond : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 ≤ 0)
    (hboch : 2 / n * F ^ 2 ≤ ΔF + 2 * inner ℝ gf gF) (hgw : ‖gw‖ ≤ 2 * L)
    (hΔw : -2 * n ≤ Δw) :
    2 * (w * Real.sqrt F) ^ 2 ≤
      (4 * n ^ 2 + 24 * n) * L ^ 2 + 8 * n * L * (w * Real.sqrt F) := by
  have hc := contact_inequality hn hF hw hgf hfirst hsecond hboch
  set Y := w * Real.sqrt F with hYdef
  have hY : 0 ≤ Y := by positivity
  have ha : 0 ≤ ‖gw‖ := norm_nonneg _
  have hterm1 : -2 * w * Δw ≤ 4 * n * L ^ 2 := by nlinarith
  have hterm2 : 6 * ‖gw‖ ^ 2 ≤ 24 * L ^ 2 := by nlinarith
  have hterm3 : 4 * Y * ‖gw‖ ≤ 8 * L * Y := by nlinarith
  have hpage : 2 / n * Y ^ 2 ≤ (4 * n + 24) * L ^ 2 + 8 * L * Y := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpage hn.le
  have hn' : n ≠ 0 := hn.ne'
  calc 2 * Y ^ 2 = n * (2 / n * Y ^ 2) := by field_simp
    _ ≤ n * ((4 * n + 24) * L ^ 2 + 8 * L * Y) := hmul
    _ = (4 * n ^ 2 + 24 * n) * L ^ 2 + 8 * n * L * Y := by ring

/-- The radius is positive: `0 < w ≤ L²` gives `L ≠ 0`, and `‖∇w‖ ≤ 2L` gives `L ≥ 0`. -/
theorem radius_pos {V : Type*} [NormedAddCommGroup V] {L w : ℝ} {gw : V}
    (hw : 0 < w) (hwL : w ≤ L ^ 2) (hgw : ‖gw‖ ≤ 2 * L) : 0 < L := by
  have hL0 : 0 ≤ L := by linarith [norm_nonneg gw]
  rcases hL0.lt_or_eq with h | h
  · exact h
  · subst h
    norm_num at hwL
    linarith

/-- **Yau's contact bound** (page `yau.html#calculation`). At the contact point the weighted
slope `Y = w √F` satisfies `Y ≤ 7nL`, for `n ≥ 1`. This is `contact_quadratic` followed by
completing the square (`quadratic_seven_bound`, the published `cutoff_bound`); `n ≥ 1` is
used only in the last step, and `L > 0` is derived by `radius_pos`. -/
theorem yau_contact_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n L F w ΔF Δw : ℝ} {gf gw gF : V} (hn : 1 ≤ n) (hF : 0 < F) (hw : 0 < w)
    (hwL : w ≤ L ^ 2) (hgf : ‖gf‖ ^ 2 = F) (hfirst : gF = -(2 * F / w) • gw)
    (hsecond : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 ≤ 0)
    (hboch : 2 / n * F ^ 2 ≤ ΔF + 2 * inner ℝ gf gF) (hgw : ‖gw‖ ≤ 2 * L)
    (hΔw : -2 * n ≤ Δw) :
    w * Real.sqrt F ≤ 7 * n * L :=
  quadratic_seven_bound hn (radius_pos hw hwL hgw)
    (contact_quadratic (by linarith) hF hw hwL hgf hfirst hsecond hboch hgw hΔw)

/-- **The center estimate** (page `yau.html#calculation`). If the slope `s = |∇ log u|(p)`
at the center satisfies `L² s ≤ Y = w √F` (this is `H(p) ≤ H(x)` after a square root, since
`r(p) = 0`), then `s ≤ 7n/L`. Letting `L` increase to `R` gives the Cheng–Yau estimate
`|∇u|(p)/u(p) ≤ 7n/R`. -/
theorem center_slope_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n L F w ΔF Δw s : ℝ} {gf gw gF : V} (hn : 1 ≤ n) (hF : 0 < F) (hw : 0 < w)
    (hwL : w ≤ L ^ 2) (hgf : ‖gf‖ ^ 2 = F) (hfirst : gF = -(2 * F / w) • gw)
    (hsecond : ΔF / F + 2 * Δw / w - 6 * ‖gw‖ ^ 2 / w ^ 2 ≤ 0)
    (hboch : 2 / n * F ^ 2 ≤ ΔF + 2 * inner ℝ gf gF) (hgw : ‖gw‖ ≤ 2 * L)
    (hΔw : -2 * n ≤ Δw) (hs : L ^ 2 * s ≤ w * Real.sqrt F) :
    s ≤ 7 * n / L := by
  have hL := radius_pos hw hwL hgw
  have hY := yau_contact_bound hn hF hw hwL hgf hfirst hsecond hboch hgw hΔw
  rw [le_div_iff₀ hL]
  have h : L * (s * L) ≤ L * (7 * n) := by nlinarith
  exact le_of_mul_le_mul_left h hL

end RicciFlow.Analysis.YauContact
