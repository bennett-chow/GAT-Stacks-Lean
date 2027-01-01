/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The real-number estimate behind the radial local lower bound

A helper of `CodimTwoTdrrmRowRadiusRatioLocalLowerProof.lean`. With `a = T - t ≥ s = T - t'`,
the almost radial potential
`4a(-log Kₜ - (m/2) log(4πa) - 𝒩(r²)) - Σ yₜ²` at the earlier time is at least its value
`4s(-log K₀ - (m/2) log(4πs) - 𝒩(1)) - Σ y₀²` at `t'` minus an explicit error, provided
`𝒩(r²) ≤ 0`, the kernel has a floor `c₀`, and kernel and coordinates are Lipschitz in time.
-/

set_option autoImplicit false
namespace RicciFlow.Bamler.Structure

/-- `|log x - log y| ≤ |x - y| / c` for `x, y ≥ c > 0`. -/
theorem abs_log_sub_log_le_of_ge {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / c := by
  have hx0 : 0 < x := hc.trans_le hx
  have hy0 : 0 < y := hc.trans_le hy
  have key : ∀ u v : ℝ, c ≤ u → c ≤ v → 0 < v → Real.log u - Real.log v ≤ |u - v| / c := by
    intro u v hu hv hv0
    have hu0 : 0 < u := hc.trans_le hu
    have h1 : Real.log u - Real.log v = Real.log (u / v) := (Real.log_div hu0.ne' hv0.ne').symm
    have h2 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
    have h3 : u / v - 1 = (u - v) / v := by field_simp
    have h4 : (u - v) / v ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv0.le
    have h5 : |u - v| / v ≤ |u - v| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hv
    linarith
  rw [abs_le]
  constructor
  · have := key y x hy hx hx0
    rw [abs_sub_comm] at this
    linarith
  · exact key x y hx hy hy0

/-- **The real estimate.** -/
theorem potential_lower_real {k : ℕ} (m s a c₀ C Cy Nr N1 Kt K0 : ℝ) (yt y0 : Fin k → ℝ)
    (ha : s ≤ a) (hs : 0 ≤ s) (hc₀ : 0 < c₀) (hKt : c₀ ≤ Kt) (hK0 : c₀ ≤ K0)
    (hKd : |Kt - K0| ≤ C * (a - s)) (hyt : ∀ j, |yt j| ≤ Cy) (hy0 : ∀ j, |y0 j| ≤ Cy)
    (hyd : ∀ j, |yt j - y0 j| ≤ Cy * (a - s)) (hNr : Nr ≤ 0) :
    4 * s * (-Real.log K0 - m / 2 * Real.log (4 * Real.pi * s) - N1) - ∑ j, y0 j ^ 2 -
      ((a - s) * (4 * |Real.log K0| + 4 * a * C / c₀ + 2 * k * Cy ^ 2) +
        2 * |m| * |a * Real.log (4 * Real.pi * a) - s * Real.log (4 * Real.pi * s)| +
        4 * s * |N1 - Nr|) ≤
    4 * a * (-Real.log Kt - m / 2 * Real.log (4 * Real.pi * a) - Nr) - ∑ j, yt j ^ 2 := by
  have has : 0 ≤ a - s := sub_nonneg.mpr ha
  have ha0 : 0 ≤ a := hs.trans ha
  have hL : |Real.log Kt - Real.log K0| ≤ C * (a - s) / c₀ :=
    (abs_log_sub_log_le_of_ge hc₀ hKt hK0).trans (div_le_div_of_nonneg_right hKd hc₀.le)
  have h1 : 4 * a * (Real.log Kt - Real.log K0) ≤ (a - s) * (4 * a * C / c₀) := by
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hL) (by positivity : 0 ≤ 4 * a)
    have e : 4 * a * (C * (a - s) / c₀) = (a - s) * (4 * a * C / c₀) := by ring
    linarith
  have h2 : 4 * (a - s) * Real.log K0 ≤ 4 * (a - s) * |Real.log K0| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have h3 : m * (a * Real.log (4 * Real.pi * a) - s * Real.log (4 * Real.pi * s)) ≤
      |m| * |a * Real.log (4 * Real.pi * a) - s * Real.log (4 * Real.pi * s)| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h4 : 0 ≤ -(4 * (a - s) * Nr) := by nlinarith
  have h5 : -(4 * s * |N1 - Nr|) ≤ 4 * s * (N1 - Nr) := by
    have := neg_abs_le (N1 - Nr)
    nlinarith
  have hy : ∀ j, yt j ^ 2 - y0 j ^ 2 ≤ Cy * (a - s) * (2 * Cy) := by
    intro j
    have e : yt j ^ 2 - y0 j ^ 2 = (yt j - y0 j) * (yt j + y0 j) := by ring
    have hp : |yt j + y0 j| ≤ 2 * Cy := by
      have := abs_add_le (yt j) (y0 j)
      linarith [hyt j, hy0 j]
    have hq : 0 ≤ Cy * (a - s) := (abs_nonneg _).trans (hyd j)
    calc yt j ^ 2 - y0 j ^ 2 = (yt j - y0 j) * (yt j + y0 j) := e
      _ ≤ |(yt j - y0 j) * (yt j + y0 j)| := le_abs_self _
      _ = |yt j - y0 j| * |yt j + y0 j| := abs_mul _ _
      _ ≤ Cy * (a - s) * (2 * Cy) :=
          mul_le_mul (hyd j) hp (abs_nonneg _) hq
  have hsum : ∑ j, yt j ^ 2 - ∑ j, y0 j ^ 2 ≤ (a - s) * (2 * k * Cy ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j, (yt j ^ 2 - y0 j ^ 2) ≤ ∑ _j : Fin k, Cy * (a - s) * (2 * Cy) :=
          Finset.sum_le_sum fun j _ => hy j
      _ = (a - s) * (2 * k * Cy ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  linear_combination h1 + h2 + 2 * h3 + h4 + h5 + hsum

/-- **The first error term is small.** With `c₀ ≤ K₀ ≤ C`, `0 ≤ a - s ≤ 2τ ≤ 1` and
`τ ≤ ε / (2(B + 1))`, where `B = 4(|log c₀| + |log C|) + 4(s + 1)|C|/c₀ + 2k Cy²`. -/
theorem error_one_le {k : ℕ} {s a c₀ C Cy K0 τ ε : ℝ} (hs : 0 ≤ s) (hc₀ : 0 < c₀)
    (hK0 : c₀ ≤ K0) (hK0C : K0 ≤ C) (hgap0 : 0 ≤ a - s) (hgap : a - s ≤ 2 * τ)
    (hτ1 : τ ≤ 1 / 2)
    (hτB : τ ≤ ε / (2 * (4 * (|Real.log c₀| + |Real.log C|) + 4 * (s + 1) * |C| / c₀ +
      2 * k * Cy ^ 2 + 1))) :
    (a - s) * (4 * |Real.log K0| + 4 * a * C / c₀ + 2 * k * Cy ^ 2) ≤ ε := by
  set B : ℝ := 4 * (|Real.log c₀| + |Real.log C|) + 4 * (s + 1) * |C| / c₀ + 2 * k * Cy ^ 2
    with hBdef
  have hC0 : 0 ≤ C := hc₀.le.trans (hK0.trans hK0C)
  have hB : 0 ≤ B := by positivity
  have hLk : |Real.log K0| ≤ |Real.log c₀| + |Real.log C| := by
    have h1 := Real.log_le_log hc₀ hK0
    have h2 := Real.log_le_log (hc₀.trans_le hK0) hK0C
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c₀), abs_nonneg (Real.log C)]
    · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c₀)]
  have hin : 4 * a * C / c₀ ≤ 4 * (s + 1) * |C| / c₀ := by
    rw [abs_of_nonneg hC0]
    refine div_le_div_of_nonneg_right ?_ hc₀.le
    exact mul_le_mul_of_nonneg_right (by linarith) hC0
  have hinner : 4 * |Real.log K0| + 4 * a * C / c₀ + 2 * k * Cy ^ 2 ≤ B := by
    rw [hBdef]
    linarith
  have hτε : τ * (2 * (B + 1)) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hτB
  calc (a - s) * (4 * |Real.log K0| + 4 * a * C / c₀ + 2 * k * Cy ^ 2)
      ≤ (a - s) * B := mul_le_mul_of_nonneg_left hinner hgap0
    _ ≤ 2 * τ * B := mul_le_mul_of_nonneg_right hgap hB
    _ ≤ ε := by nlinarith

end RicciFlow.Bamler.Structure
