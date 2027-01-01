/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ProductGaussianTwoPoint
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus

/-!
# The Gaussian law of the two-point shrinking soliton: real analysis

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Definition 3.1(6) (the Gaussian regularization law), Lemma 3.3 (its restricted form) and
Definitions 3.40–3.42 (metric solitons). This file is the real-analysis core of the two-point
shrinking soliton `𝒯`, the first factor of the refutation of the Euclidean Proposition 3.45.

Write `Φ = gaussianProfile` (the CDF of `N(0, 2)`), `φ = gaussianDensity = Φ'` and
`K = gaussianQuantileReal = Φ⁻¹`. The soliton `𝒯` has slices `{0, c√|t|}` over `(-∞, 0)` and
backward kernels that keep a point with probability `p = (1 + λ)/2`, `λ = √(t/s)`. For data
`f(0) = a`, `f(c√|s|) = b` the evolved values are the two-point mixtures
`K(p Φ(a) + (1 - p) Φ(b))` and `K((1 - p) Φ(a) + p Φ(b))` (`twoPointMixture`); their difference
is `twoPointGap a b λ`.

**Main results.**
- `two_mul_add_cube_div_le`: for `b ≤ a`, the pointwise inequality
  `2(a - b) + (a - b)³/12 ≤ (Φ(a) - Φ(b))(1/φ(a) + 1/φ(b))`. It follows from
  `φ(x) ≥ φ(z)(1 + (z² - x²)/4)` (from `exp y ≥ 1 + y`), integrated over `[b, a]` through the
  monotonicity of an explicit antiderivative, at `z = a` and `z = b`.
- `sub_mul_one_add_div_sq_le`: hence, for `c² ≥ 24`, the inequality (★)
  `δ(1 + δ²/c²) ≤ ½(Φ(a) - Φ(b))(1/φ(a) + 1/φ(b))`, `δ = a - b`.
- `one_add_div_sq_le_twoPointGap`: for `c² ≥ 24`, `0 < λ ≤ 1` and `b < a`,
  `1 + c²/(a - b)² ≤ λ²(1 + c²/δ_λ²)`, where `δ_λ = twoPointGap a b λ`. The function
  `Q(λ) = λ²(1 + c²/δ_λ²)` is antitone on `(0, 1]`: since `Φ(A) - Φ(B) = λ(Φ(a) - Φ(b))` at
  the evolved values `A, B`, the pointwise inequality at `(A, B)` gives
  `Q'(λ) ≤ λ(24 - c²)/12 ≤ 0`.
- `abs_twoPointMixture_sub_le_soliton`: the slice form. If `s ≤ t < 0`, `T > 0` and
  `|a - b| ≤ |c|√|s| / √T`, then the two mixtures with `p = (1 + √(t/s))/2` differ by at most
  `|c|√|t| / √(t - s + T)`. This is exactly the restricted Gaussian law of journal Lemma 3.3 for
  the two-point slices `{0, c√|s|}` and `{0, c√|t|}`; the flow is assembled in
  `ProductSolitonEuclideanTwoPoint.lean`.

Remark (not formalized here): the threshold `c² ≥ 24` is sharp for (★). With Bamler's
normalization (`Φ` the distribution function of `N(0, 2)`, `φ(z) = e^{-z²/4}/√(4π)`), at
`a = -b → 0` one has `(Φ a - Φ b)((φ a)⁻¹ + (φ b)⁻¹) = 2δ + δ³/12 + O(δ⁵)`, the cubic term of
`two_mul_add_cube_div_le`, so (★) fails near the diagonal for `c² < 24`. The counterexample uses
`c = 20`.
-/

open Set Filter Topology

noncomputable section

namespace Bamler.MetricFlow.ProductSolitonEuclidean

/-! ### The pointwise inequality -/

/-- The density is bounded below by its tangent parabola in the exponent:
`φ(z)(1 + (z² - x²)/4) ≤ φ(x)`, from `1 + y ≤ exp y`. -/
theorem gaussianDensity_mul_one_add_le (z x : ℝ) :
    gaussianDensity z * (1 + (z ^ 2 - x ^ 2) / 4) ≤ gaussianDensity x := by
  unfold gaussianDensity
  have he : Real.exp (-(z ^ 2) / 4) * Real.exp ((z ^ 2 - x ^ 2) / 4) =
      Real.exp (-(x ^ 2) / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := Real.add_one_le_exp ((z ^ 2 - x ^ 2) / 4)
  have hP : 0 ≤ (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 4) := by positivity
  calc (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 4) * (1 + (z ^ 2 - x ^ 2) / 4)
      ≤ (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 4) *
          Real.exp ((z ^ 2 - x ^ 2) / 4) := mul_le_mul_of_nonneg_left (by linarith) hP
    _ = (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 4) := by rw [mul_assoc, he]

/-- The profile increment over `[b, a]` is at least the integral of the tangent-parabola
minorant of the density centred at `z`:
`φ(z)((a - b) + (z²(a - b) - (a³ - b³)/3)/4) ≤ Φ(a) - Φ(b)`. -/
theorem gaussianDensity_mul_le_gaussianProfile_sub (z : ℝ) {a b : ℝ} (hba : b ≤ a) :
    gaussianDensity z * ((a - b) + (z ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4) ≤
      gaussianProfile a - gaussianProfile b := by
  set G : ℝ → ℝ := fun x =>
    gaussianProfile x - gaussianDensity z * (x + (z ^ 2 * x - x ^ 3 / 3) / 4) with hG
  have hd (x : ℝ) : HasDerivAt G
      (gaussianDensity x - gaussianDensity z * (1 + (z ^ 2 - x ^ 2) / 4)) x := by
    have h1 : HasDerivAt (fun x : ℝ => x + (z ^ 2 * x - x ^ 3 / 3) / 4)
        (1 + (z ^ 2 - x ^ 2) / 4) x := by
      have h := (hasDerivAt_id' x).add
        ((((hasDerivAt_id' x).const_mul (z ^ 2)).sub ((hasDerivAt_pow 3 x).div_const 3)).div_const
          4)
      convert h using 1
      norm_num
    exact (hasDerivAt_gaussianProfile_density x).sub (h1.const_mul _)
  have hmono : Monotone G := monotone_of_hasDerivAt_nonneg hd fun x =>
    sub_nonneg.mpr (gaussianDensity_mul_one_add_le z x)
  have hGab := hmono hba
  simp only [hG] at hGab
  have he : gaussianDensity z * ((a - b) + (z ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4) =
      gaussianDensity z * (a + (z ^ 2 * a - a ^ 3 / 3) / 4) -
        gaussianDensity z * (b + (z ^ 2 * b - b ^ 3 / 3) / 4) := by ring
  rw [he]
  linarith

/-- **The pointwise inequality (★).** For `b ≤ a`,
`2(a - b) + (a - b)³/12 ≤ (Φ(a) - Φ(b))(1/φ(a) + 1/φ(b))`. Half of the right side controls
the rate of the two-point soliton; `c² ≥ 24` turns `(a - b)³/24` into the curvature term
`(a - b)³/c²`. -/
theorem two_mul_add_cube_div_le {a b : ℝ} (hba : b ≤ a) :
    2 * (a - b) + (a - b) ^ 3 / 12 ≤
      (gaussianProfile a - gaussianProfile b) *
        ((gaussianDensity a)⁻¹ + (gaussianDensity b)⁻¹) := by
  have ha := gaussianDensity_mul_le_gaussianProfile_sub a hba
  have hb := gaussianDensity_mul_le_gaussianProfile_sub b hba
  have hpa := gaussianDensity_pos a
  have hpb := gaussianDensity_pos b
  have ha' : (a - b) + (a ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4 ≤
      (gaussianProfile a - gaussianProfile b) * (gaussianDensity a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpa]
    linarith
  have hb' : (a - b) + (b ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4 ≤
      (gaussianProfile a - gaussianProfile b) * (gaussianDensity b)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpb]
    linarith
  have hsum : (a - b) + (a ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4 +
      ((a - b) + (b ^ 2 * (a - b) - (a ^ 3 - b ^ 3) / 3) / 4) =
        2 * (a - b) + (a - b) ^ 3 / 12 := by ring
  rw [mul_add, ← hsum]
  exact add_le_add ha' hb'

/-- **The pointwise inequality (★) with the soliton constant.** For `c² ≥ 24` and `b ≤ a`,
with `δ = a - b`: `δ(1 + δ²/c²) ≤ ½(Φ(a) - Φ(b))(1/φ(a) + 1/φ(b))`. -/
theorem sub_mul_one_add_div_sq_le {c : ℝ} (hc : 24 ≤ c ^ 2) {a b : ℝ} (hba : b ≤ a) :
    (a - b) * (1 + (a - b) ^ 2 / c ^ 2) ≤
      (gaussianProfile a - gaussianProfile b) *
        ((gaussianDensity a)⁻¹ + (gaussianDensity b)⁻¹) / 2 := by
  have h := two_mul_add_cube_div_le hba
  have hδ : 0 ≤ a - b := sub_nonneg.mpr hba
  have h3 : (a - b) ^ 3 / c ^ 2 ≤ (a - b) ^ 3 / 24 :=
    div_le_div_of_nonneg_left (pow_nonneg hδ 3) (by norm_num) hc
  have he : (a - b) * (1 + (a - b) ^ 2 / c ^ 2) = (a - b) + (a - b) ^ 3 / c ^ 2 := by ring
  rw [he]
  linarith

/-! ### The two-point gap along the soliton -/

/-- The gap `K(p Φ(a) + (1 - p) Φ(b)) - K((1 - p) Φ(a) + p Φ(b))` of the two evolved values of
the two-point soliton, with stay probability `p = (1 + λ)/2`. -/
def twoPointGap (a b lam : ℝ) : ℝ :=
  twoPointMixture ((1 + lam) / 2) a b - twoPointMixture ((1 + lam) / 2) b a

/-- Exchanging the two values negates the gap. -/
theorem twoPointGap_swap (a b lam : ℝ) : twoPointGap b a lam = -twoPointGap a b lam := by
  unfold twoPointGap
  ring

/-- With no elapsed time (`λ = 1`, `p = 1`) the gap is the initial difference. -/
@[simp] theorem twoPointGap_one (a b : ℝ) : twoPointGap a b 1 = a - b := by
  simp [twoPointGap, twoPointMixture]

/-- Equal values have zero gap. -/
@[simp] theorem twoPointGap_self (a lam : ℝ) : twoPointGap a a lam = 0 := by
  simp [twoPointGap]

section Gap

variable {a b lam : ℝ}

/-- For `0 < λ ≤ 1` the stay probability `(1 + λ)/2` lies in `[0, 1]`. -/
private theorem stay_mem (h0 : 0 < lam) (h1 : lam ≤ 1) :
    0 ≤ (1 + lam) / 2 ∧ (1 + lam) / 2 ≤ 1 :=
  ⟨by linarith, by linarith⟩

/-- The two mixture arguments differ by `λ (Φ(a) - Φ(b))`. -/
private theorem arg_sub (a b lam : ℝ) :
    ((1 + lam) / 2 * gaussianProfile a + (1 - (1 + lam) / 2) * gaussianProfile b) -
      ((1 + lam) / 2 * gaussianProfile b + (1 - (1 + lam) / 2) * gaussianProfile a) =
        lam * (gaussianProfile a - gaussianProfile b) := by
  ring

/-- For `b < a` and `0 < λ ≤ 1` the gap is positive. -/
theorem twoPointGap_pos (hba : b < a) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    0 < twoPointGap a b lam := by
  obtain ⟨hp0, hp1⟩ := stay_mem h0 h1
  have hΦ : gaussianProfile b < gaussianProfile a := strictMono_gaussianProfile hba
  have hlt := arg_sub a b lam
  have hpos : 0 < lam * (gaussianProfile a - gaussianProfile b) :=
    mul_pos h0 (sub_pos.mpr hΦ)
  unfold twoPointGap twoPointMixture
  exact sub_pos.mpr (strictMonoOn_gaussianQuantileReal (twoPointMixture_arg_mem hp0 hp1 b a)
    (twoPointMixture_arg_mem hp0 hp1 a b) (by linarith))

/-- The derivative of the gap in `λ`: `δ_λ' = ((Φ(a) - Φ(b))/2)(1/φ(A) + 1/φ(B))`, where
`A, B` are the two evolved values. -/
theorem hasDerivAt_twoPointGap (h0 : 0 < lam) (h1 : lam ≤ 1) :
    HasDerivAt (twoPointGap a b)
      ((gaussianProfile a - gaussianProfile b) / 2 *
        ((gaussianDensity (twoPointMixture ((1 + lam) / 2) a b))⁻¹ +
          (gaussianDensity (twoPointMixture ((1 + lam) / 2) b a))⁻¹)) lam := by
  obtain ⟨hp0, hp1⟩ := stay_mem h0 h1
  have hin (u v : ℝ) : HasDerivAt (fun l : ℝ => (1 + l) / 2 * u + (1 - (1 + l) / 2) * v)
      ((u - v) / 2) lam := by
    have h : (fun l : ℝ => (1 + l) / 2 * u + (1 - (1 + l) / 2) * v) =
        fun l => (u + v) / 2 + l * ((u - v) / 2) := by
      funext l
      ring
    rw [h]
    exact (((hasDerivAt_id' lam).mul_const ((u - v) / 2)).const_add ((u + v) / 2)).congr_deriv
      (one_mul _)
  have hA := (hasDerivAt_gaussianQuantileReal (twoPointMixture_arg_mem hp0 hp1 a b)).comp lam
    (hin (gaussianProfile a) (gaussianProfile b))
  have hB := (hasDerivAt_gaussianQuantileReal (twoPointMixture_arg_mem hp0 hp1 b a)).comp lam
    (hin (gaussianProfile b) (gaussianProfile a))
  exact (hA.sub hB).congr_deriv (by unfold twoPointMixture; ring)

/-- The profile values of the two evolved values differ by `λ (Φ(a) - Φ(b))`. -/
theorem gaussianProfile_twoPointMixture_sub (h0 : 0 < lam) (h1 : lam ≤ 1) :
    gaussianProfile (twoPointMixture ((1 + lam) / 2) a b) -
        gaussianProfile (twoPointMixture ((1 + lam) / 2) b a) =
      lam * (gaussianProfile a - gaussianProfile b) := by
  obtain ⟨hp0, hp1⟩ := stay_mem h0 h1
  rw [gaussianProfile_twoPointMixture hp0 hp1, gaussianProfile_twoPointMixture hp0 hp1]
  ring

/-- **Monotonicity along the two-point soliton.** For `c² ≥ 24`, `0 < λ ≤ 1` and `b < a`,
`1 + c²/(a - b)² ≤ λ²(1 + c²/δ_λ²)` with `δ_λ = twoPointGap a b λ`: the function
`Q(λ) = λ²(1 + c²/δ_λ²)` is antitone on `(0, 1]`, by the pointwise inequality
`two_mul_add_cube_div_le` at the evolved values. -/
theorem one_add_div_sq_le_twoPointGap {c : ℝ} (hc : 24 ≤ c ^ 2) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hba : b < a) :
    1 + c ^ 2 / (a - b) ^ 2 ≤ lam ^ 2 * (1 + c ^ 2 / twoPointGap a b lam ^ 2) := by
  set Q : ℝ → ℝ := fun l => l ^ 2 * (1 + c ^ 2 * (twoPointGap a b l ^ 2)⁻¹) with hQ
  -- the derivative of `Q` at every `l ∈ (0, 1]` is nonpositive
  have hderiv : ∀ l ∈ Icc lam 1, ∃ Q', HasDerivAt Q Q' l ∧ Q' ≤ 0 := by
    intro l hl
    have hl0 : 0 < l := lt_of_lt_of_le h0 hl.1
    have hl1 : l ≤ 1 := hl.2
    obtain ⟨hp0, hp1⟩ := stay_mem hl0 hl1
    set A := twoPointMixture ((1 + l) / 2) a b with hA
    set B := twoPointMixture ((1 + l) / 2) b a with hB
    set w := gaussianProfile a - gaussianProfile b with hw
    set S := (gaussianDensity A)⁻¹ + (gaussianDensity B)⁻¹ with hS
    set D := twoPointGap a b l with hD
    have hDpos : 0 < D := twoPointGap_pos hba hl0 hl1
    have hDne : D ≠ 0 := hDpos.ne'
    have hDAB : D = A - B := rfl
    have hBA : B ≤ A := by linarith
    have hDd : HasDerivAt (twoPointGap a b) (w / 2 * S) l := hasDerivAt_twoPointGap hl0 hl1
    have hQd := (hasDerivAt_pow 2 l).fun_mul
      ((((hDd.fun_pow 2).fun_inv (pow_ne_zero 2 hDne)).const_mul (c ^ 2)).const_add 1)
    rw [← hD] at hQd
    -- the pointwise inequality at the evolved values
    have hX : 2 * D + D ^ 3 / 12 ≤ l * (w * S) := by
      have h := two_mul_add_cube_div_le hBA
      have hdiff : gaussianProfile A - gaussianProfile B = l * w :=
        gaussianProfile_twoPointMixture_sub (a := a) (b := b) hl0 hl1
      rw [hdiff, ← hDAB, mul_assoc] at h
      exact h
    refine ⟨l / D ^ 3 * (2 * D ^ 3 + 2 * c ^ 2 * D - c ^ 2 * (l * (w * S))), ?_, ?_⟩
    · refine hQd.congr_deriv ?_
      norm_num
      field_simp
      ring
    · have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
      have hD3 : 0 < D ^ 3 := pow_pos hDpos 3
      have hinner : 2 * D ^ 3 + 2 * c ^ 2 * D - c ^ 2 * (l * (w * S)) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hX hc0, mul_nonneg (sub_nonneg.mpr hc) hD3.le]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hl0.le hD3.le) hinner
  have hanti : AntitoneOn Q (Icc lam 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc lam 1) ?_ ?_ ?_
    · intro l hl
      obtain ⟨Q', hQ', -⟩ := hderiv l hl
      exact hQ'.continuousAt.continuousWithinAt
    · intro l hl
      obtain ⟨Q', hQ', -⟩ := hderiv l (interior_subset hl)
      exact hQ'.differentiableAt.differentiableWithinAt
    · intro l hl
      obtain ⟨Q', hQ', hQ'0⟩ := hderiv l (interior_subset hl)
      rw [hQ'.deriv]
      exact hQ'0
  have hle := hanti ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  simp only [hQ, twoPointGap_one, one_pow, one_mul] at hle
  simpa only [div_eq_mul_inv] using hle

end Gap

/-! ### The slice form: the restricted Gaussian law of the two-point soliton -/

/-- **The restricted Gaussian law of the two-point soliton**, slice form. Let `c² ≥ 24`,
`s ≤ t < 0` and `T > 0`, and put `p = (1 + √(t/s))/2`. If two values satisfy
`|a - b| ≤ |c|√|s| / √T` (the data are `T^{-1/2}`-Lipschitz on `{0, c√|s|}`), then the two
evolved values `K(p Φ(a) + (1 - p) Φ(b))` and `K((1 - p) Φ(a) + p Φ(b))` differ by at most
`|c|√|t| / √(t - s + T)` (they are `(t - s + T)^{-1/2}`-Lipschitz on `{0, c√|t|}`). -/
theorem abs_twoPointMixture_sub_le_soliton {c : ℝ} (hc : 24 ≤ c ^ 2) {s t T : ℝ} (hst : s ≤ t)
    (ht : t < 0) (hT : 0 < T) {a b : ℝ}
    (hab : |a - b| ≤ (Real.sqrt T)⁻¹ * (|c| * Real.sqrt (-s))) :
    |twoPointMixture ((1 + Real.sqrt (t / s)) / 2) a b -
        twoPointMixture ((1 + Real.sqrt (t / s)) / 2) b a| ≤
      (Real.sqrt (t - s + T))⁻¹ * (|c| * Real.sqrt (-t)) := by
  have hs : s < 0 := lt_of_le_of_lt hst ht
  have hs0 : s ≠ 0 := hs.ne
  have hts0 : 0 < t / s := div_pos_of_neg_of_neg ht hs
  have hts1 : t / s ≤ 1 := (div_le_one_of_neg hs).mpr hst
  set lam := Real.sqrt (t / s) with hlam
  have hl0 : 0 < lam := Real.sqrt_pos.mpr hts0
  have hl1 : lam ≤ 1 := Real.sqrt_le_one.mpr hts1
  have hl2 : lam ^ 2 = t / s := Real.sq_sqrt hts0.le
  have hτ : 0 < t - s + T := by linarith
  have hRHS : 0 ≤ (Real.sqrt (t - s + T))⁻¹ * (|c| * Real.sqrt (-t)) := by positivity
  change |twoPointGap a b lam| ≤ _
  wlog hba : b ≤ a generalizing a b
  · rw [twoPointGap_swap, abs_neg]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hba)
  rcases eq_or_lt_of_le hba with rfl | hlt
  · rw [twoPointGap_self, abs_zero]
    exact hRHS
  set D := twoPointGap a b lam with hD
  have hDpos : 0 < D := twoPointGap_pos hlt hl0 hl1
  rw [abs_of_pos hDpos]
  have hmono := one_add_div_sq_le_twoPointGap hc hl0 hl1 hlt
  rw [← hD] at hmono
  set δ := a - b with hδ
  have hδpos : 0 < δ := sub_pos.mpr hlt
  rw [abs_of_pos hδpos] at hab
  set u := c ^ 2 / δ ^ 2 with hu
  set v := c ^ 2 / D ^ 2 with hv
  have hu' : u * δ ^ 2 = c ^ 2 := div_mul_cancel₀ _ (pow_pos hδpos 2).ne'
  have hv' : v * D ^ 2 = c ^ 2 := div_mul_cancel₀ _ (pow_pos hDpos 2).ne'
  -- the initial bound `T ≤ |s| c² / δ²`
  have hTu : T ≤ -s * u := by
    have h1 : δ * Real.sqrt T ≤ |c| * Real.sqrt (-s) := by
      rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hT)] at hab
      exact hab
    have h2 : (δ * Real.sqrt T) ^ 2 ≤ (|c| * Real.sqrt (-s)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδpos.le (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hT.le, sq_abs,
      Real.sq_sqrt (show (0 : ℝ) ≤ -s by linarith)] at h2
    have h3 : T * δ ^ 2 ≤ (-s * u) * δ ^ 2 := by
      rw [mul_assoc, hu']
      linarith
    exact le_of_mul_le_mul_right h3 (pow_pos hδpos 2)
  -- the monotone quantity at `λ = √(t/s)`
  have hmono' : -s * (1 + u) ≤ -t * (1 + v) := by
    have h := mul_le_mul_of_nonneg_left hmono (show 0 ≤ -s by linarith)
    rw [hl2] at h
    have he : -s * (t / s * (1 + v)) = -t * (1 + v) := by
      field_simp
    linarith
  have hfin : D ^ 2 * (t - s + T) ≤ c ^ 2 * -t := by
    have h1 : t - s + T ≤ -t * v := by nlinarith
    calc D ^ 2 * (t - s + T) ≤ D ^ 2 * (-t * v) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg D)
      _ = c ^ 2 * -t := by rw [← hv']; ring
  rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hτ)]
  have hsq : (D * Real.sqrt (t - s + T)) ^ 2 ≤ (|c| * Real.sqrt (-t)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le, sq_abs, Real.sq_sqrt (show (0 : ℝ) ≤ -t by linarith)]
    exact hfin
  exact (pow_le_pow_iff_left₀ (mul_nonneg hDpos.le (Real.sqrt_nonneg _))
    (mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)) (by norm_num)).mp hsq

end Bamler.MetricFlow.ProductSolitonEuclidean
