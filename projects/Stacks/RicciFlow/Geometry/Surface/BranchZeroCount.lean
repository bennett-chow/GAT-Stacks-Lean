/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-! # The `2k` zeros of `cos (k θ + φ)` on one turn are simple

Page `minimal-submanifolds/meeks-yau/height.html`, section `#zeros` ("Why do transverse arcs
reach the branch?"). There the height difference `H` of two sheets at a branch point satisfies
`H(z) = Re(c z^k) + o(r^k)` with `c ≠ 0` and `k ≥ 1`. Dividing by `r^k` on a small circle gives,
in the limit, the angular function `Re(c e^{ikθ})`, and the page says: "Its `2k` zeros are
simple." Writing `c = |c| e^{iφ}` with `φ = arg c`, this function is `|c| cos(kθ + φ)`; that
rewriting is the companion module of the related development (branch-height-arcs) and is not repeated or
imported here. Since `|c| > 0`, the zeros of `Re(c e^{ikθ})` are exactly those of
`cos(kθ + φ)`; this reduction is not proved here.

What is proved here, for a natural number `k ≥ 1` and any real phase `φ`:

* `cos_zeros_eq_image`: the zeros of `θ ↦ cos(kθ + φ)` in the angle interval `[0, 2π)` are the
  numbers `θ_j = ((2j + 1)π/2 - φ)/k` for the `2k` consecutive integers `j` with
  `j₀ ≤ j < j₀ + 2k`, where `j₀ = ⌈φ/π - 1/2⌉`. Indeed `cos x = 0` exactly when
  `x = (2j + 1)π/2` for an integer `j`; then `θ_j ≥ 0` iff `φ ≤ (j + 1/2)π` iff `j₀ ≤ j`, and
  `θ_j < 2π` iff `(j - 2k + 1/2)π < φ` iff `j - 2k < j₀`.
* `ncard_cos_zeros`: there are exactly `2k` such zeros, since `j ↦ θ_j` is injective
  (`k ≠ 0` and `π ≠ 0`).
* `deriv_ne_zero_at_cos_zero`: each zero is simple. At a zero `θ` the derivative of
  `t ↦ cos(kt + φ)` is `-k sin(kθ + φ)`, and it is nonzero because `sin² + cos² = 1` forces
  `|sin(kθ + φ)| = 1`, while `k ≠ 0`.

The hypothesis `1 ≤ k` is needed: for `k = 0` and `φ = π/2` every angle is a zero.
-/

namespace RicciFlow.Geometry.Surface.BranchZeroCount

/-- The candidate zero `θ_n = ((2n + 1)π/2 - φ)/k` of `θ ↦ cos(kθ + φ)`, indexed by the
integer `n`: it is the angle at which `kθ + φ` equals the zero `(2n + 1)π/2` of cosine
(for `k ≠ 0`). -/
noncomputable def zeroAngle (k : ℕ) (φ : ℝ) (n : ℤ) : ℝ :=
  ((2 * n + 1) * Real.pi / 2 - φ) / k

/-- For `k ≥ 1`, the zero `θ_n` lies in the angle interval `[0, 2π)` exactly when `n` lies in
the integer interval `[j₀, j₀ + 2k)` with `j₀ = ⌈φ/π - 1/2⌉`. -/
lemma zeroAngle_mem_iff (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) (n : ℤ) :
    zeroAngle k φ n ∈ Set.Ico 0 (2 * Real.pi) ↔
      n ∈ Set.Ico ⌈φ / Real.pi - 1 / 2⌉ (⌈φ / Real.pi - 1 / 2⌉ + 2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ := Real.pi_pos
  have h1 : ⌈φ / Real.pi - 1 / 2⌉ ≤ n ↔ φ ≤ (n + 1 / 2) * Real.pi := by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ hπ]
  have h2 : n < ⌈φ / Real.pi - 1 / 2⌉ + 2 * k ↔ (n - 2 * k + 1 / 2) * Real.pi < φ := by
    rw [← sub_lt_iff_lt_add, Int.lt_ceil, lt_sub_iff_add_lt, lt_div_iff₀ hπ]
    push_cast
    constructor <;> intro h <;> linarith
  rw [Set.mem_Ico, Set.mem_Ico, h1, h2, zeroAngle, le_div_iff₀ hk0, div_lt_iff₀ hk0]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> nlinarith

/-- For `k ≥ 1`, distinct integers give distinct zeros `θ_n`; this uses `k ≠ 0` and `π ≠ 0`. -/
lemma zeroAngle_injective (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) :
    Function.Injective (zeroAngle k φ) := by
  intro a b h
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [zeroAngle, zeroAngle, div_left_inj' hk0] at h
  have h' : ((a : ℝ) - b) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact_mod_cast sub_eq_zero.mp h''
  · exact absurd h'' Real.pi_ne_zero

/-- For `k ≥ 1` (so `k ≠ 0`), each `θ_n` is a zero of `θ ↦ cos(kθ + φ)`. -/
lemma cos_zeroAngle (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) (n : ℤ) :
    Real.cos (k * zeroAngle k φ n + φ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [zeroAngle, mul_div_cancel₀ _ hk0, sub_add_cancel]
  exact Real.cos_eq_zero_iff.mpr ⟨n, rfl⟩

/-- **The zeros, listed.** For a natural number `k ≥ 1` and a real phase `φ`, the zeros of
`θ ↦ cos(kθ + φ)` in `[0, 2π)` are exactly `θ_j = ((2j + 1)π/2 - φ)/k` for the integers `j`
with `⌈φ/π - 1/2⌉ ≤ j < ⌈φ/π - 1/2⌉ + 2k`. The hypothesis `1 ≤ k` is used to divide by `k`. -/
theorem cos_zeros_eq_image (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) :
    {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos (k * θ + φ) = 0} =
      (fun j : ℤ => ((2 * j + 1) * Real.pi / 2 - φ) / k) ''
        Set.Ico ⌈φ / Real.pi - 1 / 2⌉ (⌈φ / Real.pi - 1 / 2⌉ + 2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  change _ = zeroAngle k φ '' _
  ext θ
  constructor
  · rintro ⟨hθ, hc⟩
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hc
    have hθn : θ = zeroAngle k φ n := by
      rw [zeroAngle, ← hn]; field_simp; ring
    subst hθn
    exact ⟨n, (zeroAngle_mem_iff k hk φ n).mp hθ, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(zeroAngle_mem_iff k hk φ n).mpr hn, cos_zeroAngle k hk φ n⟩

/-- **Its `2k` zeros.** For a natural number `k ≥ 1` and a real phase `φ`, the function
`θ ↦ cos(kθ + φ)` has exactly `2k` zeros in the angle interval `[0, 2π)`. Here `Set.ncard`
counts elements of a finite set (and would be `0` for an infinite set; the set is finite since
`2k ≠ 0`). The hypothesis `1 ≤ k` is used in `cos_zeros_eq_image` and for injectivity. -/
theorem ncard_cos_zeros (k : ℕ) (hk : 1 ≤ k) (φ : ℝ) :
    {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos (k * θ + φ) = 0}.ncard = 2 * k := by
  rw [cos_zeros_eq_image k hk φ]
  change (zeroAngle k φ '' _).ncard = _
  rw [Set.ncard_image_of_injective _ (zeroAngle_injective k hk φ), ← Finset.coe_Ico,
    Set.ncard_coe_finset, Int.card_Ico]
  omega

/-- **The zeros are simple.** For a natural number `k ≥ 1`, real `φ` and a zero `θ` of
`t ↦ cos(kt + φ)`, this function has derivative `-k sin(kθ + φ)` at `θ` (chain rule; this part
holds for every `k`), and that derivative is nonzero: `cos(kθ + φ) = 0` gives
`sin(kθ + φ)² = 1`, and `1 ≤ k` gives `k ≠ 0`. -/
theorem deriv_ne_zero_at_cos_zero (k : ℕ) (hk : 1 ≤ k) (φ θ : ℝ)
    (h : Real.cos (k * θ + φ) = 0) :
    HasDerivAt (fun t : ℝ => Real.cos (k * t + φ)) (-(k * Real.sin (k * θ + φ))) θ ∧
      -(k * Real.sin (k * θ + φ)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have := (((hasDerivAt_id θ).const_mul (k : ℝ)).add_const φ).cos
    simp only [id] at this
    convert this using 1
    ring
  · have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hs : Real.sin (k * θ + φ) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (k * θ + φ); rw [h] at this; linarith
    have hs0 : Real.sin (k * θ + φ) ≠ 0 := by
      intro h0; rw [h0] at hs; norm_num at hs
    exact neg_ne_zero.mpr (mul_ne_zero hk0 hs0)

end RicciFlow.Geometry.Surface.BranchZeroCount
