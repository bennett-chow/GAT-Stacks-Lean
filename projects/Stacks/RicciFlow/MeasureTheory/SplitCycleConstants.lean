/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Scalar steps of the splitting iteration for the isoperimetric inequality

Source: `geometric-measure-theory/split-cycle.html` ("Closing the pieces", Chapter 7 §12),
which follows Wenger's proof of the Euclidean isoperimetric inequality. The page cuts a piece
`A` out of an integral cycle `T`, fills its boundary by `U`, and iterates. No currents are
defined here. This file checks the explicit real-number calculations used along the way.

* Fold-out `#areas`. For a cap of height `0 < h < 2` on the unit sphere (the book's range;
  a cutting circle of positive radius exists exactly when `h < 2`, and the algebra below
  holds for every `h > 0`), the disk at height `1 - h` has squared radius `h (2 - h)`;
  with cap area `2πh` the ratio disk/cap is `1 - h/2`, at most `1/2` exactly when `h ≥ 1`,
  and the saving is `πh²` (`cap_disk_ratio`). A unit vector at height `z` has squared
  distance `2(1 - z)` from the north pole, which is `< 2h` exactly when `z > 1 - h`
  (`pole_distance`). For `X(α, θ) = (sin α cos θ, sin α sin θ, cos α)` the partial
  derivatives are the stated vectors and `X_α × X_θ = sin α · X` (`sphere_orientation`). The
  equal-belts area formula `2πh` itself is not proved here; it enters only as the denominator `2πh`.
* Paragraph `#start` (inside the boxed statement `#cap`). An integer vector of total
  absolute value at most `2 · (1/4) = 1/2` is zero (`start_eq_zero`).
* Paragraph `#induct` (inside `#cap`). For real exponents, `k ≥ 2` and positive `R`, `δ`
  (and positive `C` for the bound),
  `(R^(k-1))^(k/(k-1)) = R^k` and the ratio
  `C (2^k δ R^(k-1))^(k/(k-1)) / (δ R^k) = C 2^(k²/(k-1)) δ^(1/(k-1))`
  (`induct_ratio`); if `δ ≤ 1 / (2^(k²) (2C)^(k-1))` this is at most `1/2`
  (`induct_bound`); and `δ = min (ω/2) (1 / (2^(k²) (2C)^(k-1)))` satisfies `0 < δ < ω`
  and the bound (`delta_choice`).
* Paragraph `#mass` (section `#remainder`). If `u i ≤ a i / 2` then
  `m - ∑ a + ∑ u ≤ m - (∑ a)/2`, and if also `∑ a ≥ m / (2 · 6^k)` this is at most
  `q m` with `q = 1 - 1/(4 · 6^k) ∈ (0, 1)` (`mass_round`).
* Section `#cones` and boxed statement `#round`. If `0 ≤ a i`, `s_i < 2 (m/δ)^(1/k)` and
  `∑ a ≤ m` then `s_i/(k+1) · 3a_i/2 ≤ 3/(k+1) (m/δ)^(1/k) a_i`, and the sum is at most
  `D m^(1+1/k)` with `D = 3 / ((k+1) δ^(1/k))` (`cones_bound`).
* Section `#sum`. For `0 ≤ q < 1`, `p > 0`, `m ≥ 0` and `D ≥ 0`, `(q^j m)^p = (q^p)^j m^p` and
  `∑_{j<N} D (q^j m)^p ≤ D/(1 - q^p) · m^p` (`geometric_sum`).
* Fold-out `#finite` and paragraph `#project`. `C m^p + L/(k+1) · q^N m → C m^p` as
  `N → ∞`, and `m + q^N m ≤ 2m` (`finite_rounds`).

The geometric inputs (slice bounds, cone inequality, compactness, the induction hypothesis
`M(U) ≤ C_{k-1} M(S)^{k/(k-1)}`) are not proved here.
-/

namespace RicciFlow.MeasureTheory.SplitCycleConstants

open Real Filter Topology

/-- The point of the unit sphere with colatitude `α` and longitude `θ`. -/
noncomputable def spherePoint (α θ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin α * Real.cos θ, Real.sin α * Real.sin θ, Real.cos α]

/-- The colatitude derivative `X_α` of `spherePoint`. -/
noncomputable def spherePointDAlpha (α θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos α * Real.cos θ, Real.cos α * Real.sin θ, -Real.sin α]

/-- The longitude derivative `X_θ` of `spherePoint`. -/
noncomputable def spherePointDTheta (α θ : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sin α * Real.sin θ), Real.sin α * Real.cos θ, 0]

/-- Fold-out `#areas`: the scalar identities for a cap of height `h` on the unit sphere. The
book takes `0 < h < 2`: a cutting circle of positive radius `r` with `r² + (1 - h)² = 1`
exists exactly when `h < 2`, and it collapses at `h = 2`. The algebra below holds for every
`h > 0`, which is all it assumes. The disk at height `1 - h` has squared radius
`1 - (1 - h)² = h (2 - h)`. Dividing the disk area `π h (2 - h)` by the cap area `2πh` gives
`1 - h/2` (this uses `h ≠ 0`); that ratio is at most `1/2` exactly when `h ≥ 1`; and the
saving `2πh - πh(2 - h)` equals `πh²`. -/
theorem cap_disk_ratio (h : ℝ) (h0 : 0 < h) :
    1 - (1 - h) ^ 2 = h * (2 - h) ∧
    (π * h * (2 - h)) / (2 * π * h) = 1 - h / 2 ∧
    (1 - h / 2 ≤ 1 / 2 ↔ 1 ≤ h) ∧
    2 * π * h - π * h * (2 - h) = π * h ^ 2 := by
  refine ⟨by ring, ?_, ?_, by ring⟩
  · have : π * h ≠ 0 := by positivity
    field_simp
  · constructor <;> intro <;> linarith

/-- Fold-out `#areas`: a point `(x, y, z)` of the unit sphere has squared distance
`x² + y² + (z - 1)² = 2(1 - z)` from the north pole `(0, 0, 1)`, and this is less than `2h`
exactly when `z > 1 - h`. The sphere equation is used only in the first identity. -/
theorem pole_distance (x y z h : ℝ) (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    x ^ 2 + y ^ 2 + (z - 1) ^ 2 = 2 * (1 - z) ∧ (2 * (1 - z) < 2 * h ↔ 1 - h < z) := by
  refine ⟨by linear_combination hs, ?_⟩
  constructor <;> intro <;> linarith

/-- Fold-out `#areas`: for the colatitude-longitude parametrization `spherePoint`, the
vectors `spherePointDAlpha` and `spherePointDTheta` are the partial derivatives in `α` and
`θ` (as `HasDerivAt` of the vector-valued maps), and their cross product is
`X_α × X_θ = sin α · X`, the outward normal scaled by `sin α`. -/
theorem sphere_orientation (α θ : ℝ) :
    HasDerivAt (fun a => spherePoint a θ) (spherePointDAlpha α θ) α ∧
    HasDerivAt (fun t => spherePoint α t) (spherePointDTheta α θ) θ ∧
    crossProduct (spherePointDAlpha α θ) (spherePointDTheta α θ) =
      Real.sin α • spherePoint α θ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin α).mul_const (Real.cos θ)
    · exact (Real.hasDerivAt_sin α).mul_const (Real.sin θ)
    · exact Real.hasDerivAt_cos α
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact ((Real.hasDerivAt_cos θ).const_mul (Real.sin α)).congr_deriv (by
        simp [spherePointDTheta])
    · exact (Real.hasDerivAt_sin θ).const_mul (Real.sin α)
    · exact hasDerivAt_const θ (Real.cos α)
  · ext i
    fin_cases i
    · simp [cross_apply, spherePoint, spherePointDAlpha, spherePointDTheta]
    · simp [cross_apply, spherePoint, spherePointDAlpha, spherePointDTheta]
    · simp [cross_apply, spherePoint, spherePointDAlpha, spherePointDTheta]
      linear_combination (Real.sin α * Real.cos α) * Real.sin_sq_add_cos_sq θ

/-- Paragraph `#start`: with `δ = 1/4` the slice bound is `2δ = 1/2`. An integer vector `c`
(the signed point counts of the slice) with `∑ |c i| ≤ 2 · (1/4)` is zero, since each
`|c i| ≤ 1/2 < 1`. -/
theorem start_eq_zero (n : ℕ) (c : Fin n → ℤ)
    (hc : (∑ i, |(c i : ℝ)|) ≤ 2 * (1 / 4 : ℝ)) : c = 0 := by
  funext i
  have h1 : |(c i : ℝ)| ≤ ∑ j, |(c j : ℝ)| :=
    Finset.single_le_sum (f := fun j => |(c j : ℝ)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 : |(c i : ℝ)| < 1 := by linarith
  have h3 : |c i| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3
  simp only [Pi.zero_apply]
  omega

/-- Paragraph `#induct`: exponent bookkeeping with real exponents, for `k ≥ 2`, `R > 0` and
`δ > 0` (`C` is arbitrary). First `(R^(k-1))^(k/(k-1)) = R^k`. Second, dividing
`C (2^k δ R^(k-1))^(k/(k-1))` by `δ R^k` gives `C 2^(k²/(k-1)) δ^(1/(k-1))`, using
`k/(k-1) = 1 + 1/(k-1)`. The hypothesis `k ≥ 2` makes `k - 1 ≠ 0`. -/
theorem induct_ratio (k : ℕ) (hk : 2 ≤ k) (R δ C : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    (R ^ ((k : ℝ) - 1)) ^ ((k : ℝ) / ((k : ℝ) - 1)) = R ^ (k : ℝ) ∧
    C * (2 ^ (k : ℝ) * δ * R ^ ((k : ℝ) - 1)) ^ ((k : ℝ) / ((k : ℝ) - 1)) / (δ * R ^ (k : ℝ)) =
      C * 2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * δ ^ (1 / ((k : ℝ) - 1)) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hK1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have e1 : ((k : ℝ) - 1) * ((k : ℝ) / ((k : ℝ) - 1)) = k := by field_simp
  refine ⟨by rw [← rpow_mul hR.le, e1], ?_⟩
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) hδ.le,
    ← rpow_mul hR.le, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), e1,
    show (k : ℝ) / ((k : ℝ) - 1) = 1 + 1 / ((k : ℝ) - 1) by field_simp; ring,
    rpow_add hδ, rpow_one,
    show (k : ℝ) * (1 + 1 / ((k : ℝ) - 1)) = (k : ℝ) ^ 2 / ((k : ℝ) - 1) by field_simp; ring]
  have : 0 < R ^ (k : ℝ) := by positivity
  field_simp

/-- Paragraph `#induct`: if `k ≥ 2`, `δ > 0`, `C > 0` and
`δ ≤ 1 / (2^(k²) (2C)^(k-1))` (real exponents), then `C 2^(k²/(k-1)) δ^(1/(k-1)) ≤ 1/2`.
Proof: take `(k-1)`-st roots, which are monotone because `k - 1 > 0`; the root of
`2^(k²) (2C)^(k-1)` is `2^(k²/(k-1)) · 2C`. -/
theorem induct_bound (k : ℕ) (hk : 2 ≤ k) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hb : δ ≤ 1 / (2 ^ ((k : ℝ) ^ 2) * (2 * C) ^ ((k : ℝ) - 1))) :
    C * 2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * δ ^ (1 / ((k : ℝ) - 1)) ≤ 1 / 2 := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < (k : ℝ) - 1 := by linarith
  have hie : 0 ≤ 1 / ((k : ℝ) - 1) := (one_div_pos.mpr he).le
  have hB : ((2 : ℝ) ^ ((k : ℝ) ^ 2) * (2 * C) ^ ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) =
      2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * (2 * C) := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num),
      ← rpow_mul (by positivity), show ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1)) = 1 by field_simp,
      rpow_one, show (k : ℝ) ^ 2 * (1 / ((k : ℝ) - 1)) = (k : ℝ) ^ 2 / ((k : ℝ) - 1) by ring]
  have h1 := rpow_le_rpow hδ.le hb hie
  rw [div_rpow zero_le_one (by positivity), one_rpow, hB] at h1
  have hP : 0 < (2 : ℝ) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) := by positivity
  calc C * 2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * δ ^ (1 / ((k : ℝ) - 1))
      ≤ C * 2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
          (1 / (2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * (2 * C))) := by gcongr
    _ = 1 / 2 := by field_simp

/-- Paragraph `#induct`: the choice `δ = min (ω/2) (1 / (2^(k²) (2C)^(k-1)))`, for `k ≥ 2`,
`ω > 0` (in the source, the volume of the unit `k`-ball) and `C > 0`, satisfies `0 < δ < ω`
and `C 2^(k²/(k-1)) δ^(1/(k-1)) ≤ 1/2` (by `induct_bound`). -/
theorem delta_choice (k : ℕ) (hk : 2 ≤ k) (ω C δ : ℝ) (hω : 0 < ω) (hC : 0 < C)
    (hδ : δ = min (ω / 2) (1 / (2 ^ ((k : ℝ) ^ 2) * (2 * C) ^ ((k : ℝ) - 1)))) :
    0 < δ ∧ δ < ω ∧ C * 2 ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * δ ^ (1 / ((k : ℝ) - 1)) ≤ 1 / 2 := by
  have hB : 0 < 1 / ((2 : ℝ) ^ ((k : ℝ) ^ 2) * (2 * C) ^ ((k : ℝ) - 1)) := by positivity
  have h0 : 0 < δ := hδ ▸ lt_min (by linarith) hB
  refine ⟨h0, ?_, induct_bound k hk δ C h0 hC (hδ ▸ min_le_right _ _)⟩
  rw [hδ]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- Paragraph `#mass`: the mass bookkeeping for one round, over a finite index set `s`. If
`u i ≤ a i / 2` for each `i ∈ s` (the closing estimate `M(U_i) ≤ M(A_i)/2`), then
`m - ∑ a + ∑ u ≤ m - (∑ a)/2`. If moreover `∑ a ≥ m / (2 · 6^k)`, the bound is at most
`q m` with `q = 1 - 1/(4 · 6^k)`, and `0 < q < 1`. No sign hypothesis on `m` is needed. -/
theorem mass_round {ι : Type*} (s : Finset ι) (a u : ι → ℝ) (m : ℝ) (k : ℕ)
    (hu : ∀ i ∈ s, u i ≤ a i / 2) (ha : m / (2 * 6 ^ k) ≤ ∑ i ∈ s, a i) :
    m - (∑ i ∈ s, a i) + (∑ i ∈ s, u i) ≤ m - (∑ i ∈ s, a i) / 2 ∧
    m - (∑ i ∈ s, a i) + (∑ i ∈ s, u i) ≤ (1 - 1 / (4 * 6 ^ k)) * m ∧
    0 < 1 - 1 / (4 * (6 : ℝ) ^ k) ∧ 1 - 1 / (4 * (6 : ℝ) ^ k) < 1 := by
  have hu' : (∑ i ∈ s, u i) ≤ (∑ i ∈ s, a i) / 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hu i hi).trans_eq (div_eq_mul_inv _ _)
  have h6 : (1 : ℝ) ≤ 6 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have : (1 - 1 / (4 * 6 ^ k)) * m = m - (m / (2 * 6 ^ k)) / 2 := by
      field_simp
      ring
    rw [this]
    linarith
  · have : 1 / (4 * (6 : ℝ) ^ k) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  · have : 0 < 1 / (4 * (6 : ℝ) ^ k) := by positivity
    linarith

/-- Section `#cones` and statement `#round`: for a finite index set `s`, `δ > 0`, `m ≥ 0`,
`a i ≥ 0`, radii `r i < 2 (m/δ)^(1/k)` and `∑ a ≤ m`, each cone bound satisfies
`r i/(k+1) · (3 a i/2) ≤ 3/(k+1) · (m/δ)^(1/k) · a i`, and the sum of the cone bounds is at
most `D m^(1+1/k)` with `D = 3 / ((k+1) δ^(1/k))`. Exponents are real (`k : ℕ` cast to
`ℝ`); the identity also holds for `k = 0`, where `1/k = 0` in Lean. -/
theorem cones_bound {ι : Type*} (k : ℕ) (s : Finset ι) (a r : ι → ℝ) (m δ : ℝ)
    (hδ : 0 < δ) (hm : 0 ≤ m) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hr : ∀ i ∈ s, r i < 2 * (m / δ) ^ (1 / (k : ℝ))) (hsum : (∑ i ∈ s, a i) ≤ m) :
    (∀ i ∈ s, r i / (k + 1) * (3 * a i / 2) ≤ 3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * a i) ∧
    (∑ i ∈ s, r i / (k + 1) * (3 * a i / 2)) ≤
      3 / ((k + 1) * δ ^ (1 / (k : ℝ))) * m ^ (1 + 1 / (k : ℝ)) := by
  have ht0 : 0 ≤ (m / δ) ^ (1 / (k : ℝ)) := rpow_nonneg (div_nonneg hm hδ.le) _
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hi : ∀ i ∈ s, r i / (k + 1) * (3 * a i / 2) ≤
      3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * a i := by
    intro i hi
    have h1 := (hr i hi).le
    have h2 := ha i hi
    calc r i / (k + 1) * (3 * a i / 2)
        ≤ 2 * (m / δ) ^ (1 / (k : ℝ)) / (k + 1) * (3 * a i / 2) := by gcongr
      _ = 3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * a i := by ring
  refine ⟨hi, ?_⟩
  have hd : 0 < δ ^ (1 / (k : ℝ)) := rpow_pos_of_pos hδ _
  calc (∑ i ∈ s, r i / (k + 1) * (3 * a i / 2))
      ≤ ∑ i ∈ s, 3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * a i := Finset.sum_le_sum hi
    _ = 3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * ∑ i ∈ s, a i := by rw [Finset.mul_sum]
    _ ≤ 3 / (k + 1) * (m / δ) ^ (1 / (k : ℝ)) * m := by gcongr
    _ = 3 / ((k + 1) * δ ^ (1 / (k : ℝ))) * m ^ (1 + 1 / (k : ℝ)) := by
      rw [div_rpow hm hδ.le, rpow_add' hm (by positivity), rpow_one]
      field_simp

/-- Section `#sum`: for `0 ≤ q < 1`, `p > 0`, `m ≥ 0` and `D ≥ 0` (real exponent `p`), each
term satisfies `(q^j m)^p = (q^p)^j m^p`, and the partial sum of the round bounds is
`∑_{j<N} D (q^j m)^p ≤ D/(1 - q^p) · m^p`, the geometric series with ratio `q^p < 1`.
`hD` is used for monotonicity in the last step. -/
theorem geometric_sum (q p m D : ℝ) (N : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hp : 0 < p)
    (hm : 0 ≤ m) (hD : 0 ≤ D) :
    (∀ j : ℕ, (q ^ j * m) ^ p = (q ^ p) ^ j * m ^ p) ∧
    (∑ j ∈ Finset.range N, D * (q ^ j * m) ^ p) ≤ D / (1 - q ^ p) * m ^ p := by
  have hj : ∀ j : ℕ, (q ^ j * m) ^ p = (q ^ p) ^ j * m ^ p := by
    intro j
    rw [mul_rpow (by positivity) hm, ← rpow_natCast q j, ← rpow_mul hq0, mul_comm (j : ℝ) p,
      rpow_mul hq0, rpow_natCast]
  refine ⟨hj, ?_⟩
  have hr0 : 0 ≤ q ^ p := rpow_nonneg hq0 p
  have hr1 : q ^ p < 1 := rpow_lt_one hq0 hq1 hp
  have hmp : 0 ≤ m ^ p := rpow_nonneg hm p
  have hg : (∑ j ∈ Finset.range N, (q ^ p) ^ j) ≤ 1 / (1 - q ^ p) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
    rw [pow_zero] at this
    rwa [Finset.range_eq_Ico]
  calc (∑ j ∈ Finset.range N, D * (q ^ j * m) ^ p)
      = D * m ^ p * ∑ j ∈ Finset.range N, (q ^ p) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hj]
        ring
    _ ≤ D * m ^ p * (1 / (1 - q ^ p)) := by gcongr
    _ = D / (1 - q ^ p) * m ^ p := by ring

/-- Fold-out `#finite` and paragraph `#project`: for `0 ≤ q < 1`, the mass bound
`C m^p + L/(k+1) · q^N m` of the finitely many rounds plus the last cone tends to `C m^p` as
`N → ∞`; and for `m ≥ 0` the boundary-mass bound satisfies `m + q^N m ≤ 2m`. -/
theorem finite_rounds (C L m p q : ℝ) (k : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hm : 0 ≤ m) :
    Tendsto (fun N : ℕ => C * m ^ p + L / (k + 1) * q ^ N * m) atTop (𝓝 (C * m ^ p)) ∧
    ∀ N : ℕ, m + q ^ N * m ≤ 2 * m := by
  refine ⟨?_, fun N => ?_⟩
  · have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (L / (k + 1))).mul_const
      m).const_add (C * m ^ p)
    simpa using h
  · have : q ^ N ≤ 1 := pow_le_one₀ hq0 hq1.le
    nlinarith

end RicciFlow.MeasureTheory.SplitCycleConstants
