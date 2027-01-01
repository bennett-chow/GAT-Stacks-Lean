/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The three terms of Simon's formula on the unit sphere

Source: Geometric Measure Theory, Chapter 10, §9, "Simon's monotonicity formula for surfaces"
(`geometric-measure-theory/critical-square.html`, sections `#geometry`, `#proof`, `#readings`
and `#center`).

Simon's corrected area ratio for a closed ball `B_t(p)` is `F = A + C + E` with
`A(t) = t⁻² μ(B_t(p))`, `C(t) = (2t²)⁻¹ ∫_{B_t(p)} z · H dμ` and `E(t) = 16⁻¹ ∫_{B_t(p)} |H|² dμ`,
where `z = x - p` and `H` is the mean curvature vector in the trace convention. The page
computes the three terms on the unit sphere `S²` and finds `F ≡ π`. This file checks the
explicit algebra and calculus of that computation. It does not formalize varifolds, the
sphere's measure or Simon's formula.

What is proved, in a real inner product space `E` (for the page, `E = ℝ³`):

* Chord identities. For unit vectors `x, p` with `h = ⟪x, p⟫` and `z = x - p`:
  `‖z‖² = 2 - 2h`, `⟪z, x⟫ = 1 - h`, so `⟪z, x⟫ x = (‖z‖²/2) x`, and with `H = -2x`,
  `⟪z, H⟫ = -‖z‖²`. If `x ≠ p` then `‖z‖⁻² ⟪z, x⟫ x + H/4 = 0`. On the sphere the outward
  unit normal at `x` is `x`, so `⟪z, x⟫ x` is the normal projection `z^⊥` and the last
  identity is the page's pointwise cancellation `z^⊥/r² + H/4 = 0`; that geometric reading
  (normal space, `H = -2x`) is taken from the page and not proved here.
* Cap height. For unit `x, p` and `t ≥ 0`: `‖x - p‖ ≤ t ↔ 1 - t²/2 ≤ ⟪x, p⟫`.
  The band integral `∫_{1 - t²/2}^{1} 2π dh = π t²` holds for every real `t`. That the area
  of the band `{h ∈ [h₀, h₀ + dh]}` of `S²` is `2π dh` (Archimedes) is taken from the page and
  not proved here; with it the cap `B_t(p) ∩ S²` has area `π t²` for `0 < t ≤ 2`.
* Three readings. With the band element `2π r dr` in the chord length `r` (from `|dh| = r dr`)
  and `z · H = -r²`, the page's terms become the scalar functions `areaRatio`, `mixedTerm` and
  `energyTerm` below; this reduction is taken from the page and not proved here. Proved: for
  `0 < t ≤ 2`, `A = π`, `C = -πt²/4`, `E = πt²/4`; for `t ≥ 2`, `A = 4π/t²`, `C = -4π/t²`,
  `E = π`; and `A + C + E = π` for every `t > 0`.
* Completed square. `‖q + H/4‖² = ‖q‖² + ½⟪q, H⟫ + 1/16 ‖H‖²`, and in a nontrivial space
  `a = 1/4` is the only real coefficient whose cross term `‖q + aH‖² - ‖q‖² - a²‖H‖²` equals
  `½⟪q, H⟫` for all `q, H`. Normality step: if `⟪z - w, H⟫ = 0` then `⟪z, H⟫ = ⟪w, H⟫`.
* Concentric ball. For unit `x`: `⟪x, -2x⟫ = -2`, `‖x‖⁻² ⟪x, x⟫ x + (-2x)/4 = x/2` and
  `‖x - x/2‖² = 1/4`. For radii `t ≥ 1` the page's readings are `A = 4π/t²`,
  `C = (2t²)⁻¹ · 4π · (-2)`, `E = 16⁻¹ · 2² · 4π`; proved as real identities (for every
  real `t`): `C = -4π/t²`, `E = π`, `A + C + E = π`, and `4π · (1/4) = π`. That the unit
  sphere has area `4π` is taken from the page and not proved here.
-/

open RealInnerProductSpace
open scoped Real

namespace RicciFlow.MeasureTheory.SimonSphereTerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Chord identities -/

/-- Chord identities on the unit sphere. Let `x, p` be unit vectors, `h = ⟪x, p⟫` the height of
`x` above the plane through `0` orthogonal to `p`, and `z = x - p` the chord from `p` to `x`.
Then `‖z‖² = 2 - 2h` (uses both `‖x‖ = 1` and `‖p‖ = 1`), `⟪z, x⟫ = 1 - h` (uses `‖x‖ = 1`),
hence `⟪z, x⟫ • x = (‖z‖²/2) • x`, and with `H = -2x` one has `⟪z, H⟫ = -‖z‖²`. -/
theorem chord_identities {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) :
    ‖x - p‖ ^ 2 = 2 - 2 * ⟪x, p⟫ ∧ ⟪x - p, x⟫ = 1 - ⟪x, p⟫ ∧
      ⟪x - p, x⟫ • x = (‖x - p‖ ^ 2 / 2) • x ∧ ⟪x - p, (-2 : ℝ) • x⟫ = -‖x - p‖ ^ 2 := by
  have h1 : ‖x - p‖ ^ 2 = 2 - 2 * ⟪x, p⟫ := by
    rw [norm_sub_sq_real, hx, hp]; ring
  have h2 : ⟪x - p, x⟫ = 1 - ⟪x, p⟫ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hx, real_inner_comm x p]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, h1]; congr 1; ring
  · rw [real_inner_smul_right, h2, h1]; ring

/-- Pointwise cancellation on the unit sphere. For unit vectors `x ≠ p`, with `z = x - p`,
`z^⊥ = ⟪z, x⟫ • x` (the projection of `z` on the line through the outward normal `x`) and the
trace-convention mean curvature vector `H = -2x`, one has `‖z‖⁻² • z^⊥ + H/4 = 0`.
The hypothesis `x ≠ p` makes `‖z‖² ≠ 0`. -/
theorem normal_div_sq_add_quarter_eq_zero {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1)
    (hxp : x ≠ p) :
    (1 / ‖x - p‖ ^ 2) • (⟪x - p, x⟫ • x) + (1 / 4 : ℝ) • ((-2 : ℝ) • x) = 0 := by
  obtain ⟨-, -, h3, -⟩ := chord_identities hx hp
  have hr : ‖x - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxp))
  rw [h3, smul_smul, smul_smul, ← add_smul]
  have hc : 1 / ‖x - p‖ ^ 2 * (‖x - p‖ ^ 2 / 2) + 1 / 4 * (-2 : ℝ) = 0 := by
    rw [one_div, ← mul_div_assoc, inv_mul_cancel₀ hr]; norm_num
  rw [hc, zero_smul]

/-! ### Cap height and band area -/

/-- The cap cut from the unit sphere by the closed ball `B_t(p)` centered at a unit vector `p`
is the set of heights `h = ⟪x, p⟫ ≥ 1 - t²/2`. Uses `‖x‖ = ‖p‖ = 1` through
`‖x - p‖² = 2 - 2h`, and `t ≥ 0` to compare `‖x - p‖ ≤ t` with `‖x - p‖² ≤ t²`. -/
theorem norm_sub_le_iff {x p : E} (hx : ‖x‖ = 1) (hp : ‖p‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖x - p‖ ≤ t ↔ 1 - t ^ 2 / 2 ≤ ⟪x, p⟫ := by
  obtain ⟨h1, -⟩ := chord_identities hx hp
  rw [← sq_le_sq₀ (norm_nonneg _) ht, h1]
  constructor <;> intro h <;> linarith

/-- The band integral for the cap area: `∫_{1 - t²/2}^{1} 2π dh = π t²` for every real `t`.
With Archimedes' band element `2π |dh|` (taken from the page, not proved here) and the cap
height `t²/2` for `0 < t ≤ 2`, this is the cap area `π t²`. -/
theorem band_integral (t : ℝ) : (∫ _ in (1 - t ^ 2 / 2)..1, 2 * π) = π * t ^ 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### The three readings -/

/-- The area ratio `A(t) = t⁻² μ(B_t(p) ∩ S²)` at the north pole, written with the cap area
`π · min(t, 2)²` (the cap is the whole sphere, of area `4π`, once `t ≥ 2`). The value at
`t = 0` is the junk value `0`. -/
noncomputable def areaRatio (t : ℝ) : ℝ := π * (min t 2) ^ 2 / t ^ 2

/-- The mixed term `C(t) = (2t²)⁻¹ ∫_{B_t(p)} z · H dμ` at the north pole, written with
`z · H = -r²` and the band element `2π r dr` in the chord length `r`:
`C(t) = -(2t²)⁻¹ ∫_0^{min(t, 2)} 2π r³ dr`. -/
noncomputable def mixedTerm (t : ℝ) : ℝ :=
  -(1 / (2 * t ^ 2)) * (∫ r in (0 : ℝ)..min t 2, 2 * π * r ^ 3)

/-- The energy term `E(t) = 16⁻¹ ∫_{B_t(p)} |H|² dμ` at the north pole, written with
`|H|² = 4` and the cap area `π · min(t, 2)²`. -/
noncomputable def energyTerm (t : ℝ) : ℝ := 1 / 16 * 4 * (π * (min t 2) ^ 2)

/-- The interval integral `∫_0^b 2π r³ dr = π b⁴ / 2`, used for the mixed term. -/
theorem integral_two_pi_mul_cube (b : ℝ) : (∫ r in (0 : ℝ)..b, 2 * π * r ^ 3) = π * b ^ 4 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- The three readings for `0 < t ≤ 2`: `A = π`, `C = -πt²/4`, `E = πt²/4`.
Uses `t ≤ 2` to replace `min t 2` by `t`, and `t > 0` to cancel `t²`. -/
theorem readings_of_le_two {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    areaRatio t = π ∧ mixedTerm t = -π * t ^ 2 / 4 ∧ energyTerm t = π * t ^ 2 / 4 := by
  have hm : min t 2 = t := min_eq_left ht2
  have ht : t ≠ 0 := ht0.ne'
  unfold areaRatio mixedTerm energyTerm
  rw [hm, integral_two_pi_mul_cube]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp; ring
  · ring

/-- The three readings for `t ≥ 2`, when the ball contains the whole sphere:
`A = 4π/t²`, `C = -4π/t²`, `E = π`. Uses `t ≥ 2` to replace `min t 2` by `2`. -/
theorem readings_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    areaRatio t = 4 * π / t ^ 2 ∧ mixedTerm t = -4 * π / t ^ 2 ∧ energyTerm t = π := by
  have hm : min t 2 = 2 := min_eq_right ht
  have ht0 : t ≠ 0 := by positivity
  unfold areaRatio mixedTerm energyTerm
  rw [hm, integral_two_pi_mul_cube]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · field_simp; ring
  · ring

/-- The corrected ratio `F = A + C + E` equals `π` for every radius `t > 0`. -/
theorem areaRatio_add_mixedTerm_add_energyTerm {t : ℝ} (ht : 0 < t) :
    areaRatio t + mixedTerm t + energyTerm t = π := by
  rcases le_total t 2 with h2 | h2
  · obtain ⟨hA, hC, hE⟩ := readings_of_le_two ht h2
    rw [hA, hC, hE]; ring
  · obtain ⟨hA, hC, hE⟩ := readings_of_two_le h2
    rw [hA, hC, hE]; ring

/-! ### The completed square -/

/-- Completing the square with coefficient `1/4`:
`‖q + H/4‖² = ‖q‖² + ½⟪q, H⟫ + 1/16 ‖H‖²` for all vectors `q, H`. -/
theorem norm_add_quarter_smul_sq (q H : E) :
    ‖q + (1 / 4 : ℝ) • H‖ ^ 2 = ‖q‖ ^ 2 + 1 / 2 * ⟪q, H⟫ + 1 / 16 * ‖H‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The coefficient `1/4` is forced: in a nontrivial space, if the cross term
`‖q + aH‖² - ‖q‖² - a²‖H‖²` equals `½⟪q, H⟫` for all `q, H`, then `a = 1/4`.
Nontriviality supplies a vector `v ≠ 0`, used with `q = H = v`. -/
theorem eq_quarter_of_cross_term [Nontrivial E] {a : ℝ}
    (h : ∀ q H : E, ‖q + a • H‖ ^ 2 - ‖q‖ ^ 2 - a ^ 2 * ‖H‖ ^ 2 = 1 / 2 * ⟪q, H⟫) :
    a = 1 / 4 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvv := h v v
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_self_eq_norm_sq] at hvv
  have hn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hm : (a - 1 / 4) * ‖v‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hm with ha | ha
  · linarith
  · exact absurd ha hn

/-- The normality step: if `z - w` is orthogonal to `H` (for instance `w = z^⊥` and `z - z^⊥`
tangent while `H` is normal), then `⟪z, H⟫ = ⟪w, H⟫`. -/
theorem inner_eq_of_inner_sub_eq_zero {z w H : E} (h : ⟪z - w, H⟫ = 0) :
    ⟪z, H⟫ = ⟪w, H⟫ := by
  rwa [inner_sub_left, sub_eq_zero] at h

/-! ### The concentric ball -/

/-- Center `p = 0`: for a unit vector `x` one has `z = x`, `⟪z, H⟫ = ⟪x, -2x⟫ = -2`, the
vector `‖z‖⁻² ⟪z, x⟫ x + H/4` equals `x/2`, and its squared norm `‖x - x/2‖²` is `1/4`. -/
theorem concentric_square {x : E} (hx : ‖x‖ = 1) :
    ⟪x, (-2 : ℝ) • x⟫ = -2 ∧
      (1 / ‖x‖ ^ 2) • (⟪x, x⟫ • x) + (1 / 4 : ℝ) • ((-2 : ℝ) • x) = (1 / 2 : ℝ) • x ∧
      ‖x - (1 / 2 : ℝ) • x‖ ^ 2 = 1 / 4 := by
  have hhalf : x - (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • x := by module
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx]; ring
  · rw [real_inner_self_eq_norm_sq, hx, smul_smul, smul_smul, ← add_smul]; norm_num
  · rw [hhalf, norm_smul, hx]; norm_num

/-- Center `p = 0`, radius `t ≥ 1`, with the sphere's area `4π` (taken from the page):
`C = (2t²)⁻¹ · 4π · (-2) = -4π/t²`, `E = 16⁻¹ · 2² · 4π = π`, `A + C + E = π` with
`A = 4π/t²`, and the integral of the square `4π · (1/4)` is `π`. The geometric reading
needs `t ≥ 1` (the closed ball then contains the sphere); the identities themselves hold for
every real `t`, at `t = 0` through Lean's convention `1 / 0 = 0`. -/
theorem concentric_readings (t : ℝ) :
    1 / (2 * t ^ 2) * (4 * π * (-2)) = -4 * π / t ^ 2 ∧ 1 / 16 * (2 ^ 2 * (4 * π)) = π ∧
      4 * π / t ^ 2 + 1 / (2 * t ^ 2) * (4 * π * (-2)) + 1 / 16 * (2 ^ 2 * (4 * π)) = π ∧
      4 * π * (1 / 4) = π := by
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
    exact ⟨by ring, by ring⟩
  · refine ⟨?_, by ring, ?_, by ring⟩
    · field_simp
    · field_simp; ring

end RicciFlow.MeasureTheory.SimonSphereTerms
