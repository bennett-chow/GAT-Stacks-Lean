/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # Curvature-form bounds from sectional bounds

Polarization and the first Bianchi identity control every component of an
algebraic curvature form by its sectional quadratic values. The constant is
universal and deliberately not optimized.
-/

noncomputable section
namespace DifferentialGeometry.Geometry.Curvature.IsAlgCurvForm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : V → V → V → V → ℝ}

private theorem abs_three_le (hB : IsAlgCurvForm B) {K : ℝ} (hK : 0 ≤ K)
    (hdiag : ∀ x y, |B x y x y| ≤ K * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (x y z : V) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    |B x y z y| ≤ 3 * K * ‖y‖ ^ 2 := by
  have he : 2 * B x y z y = B (x + z) y (x + z) y - B x y x y - B z y z y := by
    rw [hB.add_left, hB.add_three, hB.add_three, hB.pair_swap z y x y]
    ring
  have hn : ‖x + z‖ ≤ 2 := by linarith [norm_add_le x z]
  have ha := hdiag (x + z) y
  have hb := hdiag x y
  have hc := hdiag z y
  rw [hx] at hb
  rw [hz] at hc
  have hsum : |B (x + z) y (x + z) y - B x y x y - B z y z y| ≤
      |B (x + z) y (x + z) y| + |B x y x y| + |B z y z y| := by
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hn2 : ‖x + z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x + z)]
  have hbnd : K * ‖x + z‖ ^ 2 * ‖y‖ ^ 2 ≤ 4 * K * ‖y‖ ^ 2 := by
    nlinarith [mul_nonneg hK (sq_nonneg ‖y‖),
      mul_le_mul_of_nonneg_right hn2 (mul_nonneg hK (sq_nonneg ‖y‖))]
  rw [← he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
  nlinarith

private theorem abs_cyclic_difference_le (hB : IsAlgCurvForm B) {K : ℝ} (hK : 0 ≤ K)
    (hdiag : ∀ x y, |B x y x y| ≤ K * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (x y z w : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |B x y z w - B y z x w| ≤ 18 * K := by
  have he : B x y z w - B y z x w =
      B x (y + w) z (y + w) - B x y z y - B x w z w := by
    rw [hB.add_two, hB.add_four, hB.add_four,
      hB.pair_swap x w z y, hB.anti_first z y x w]
    ring
  have ha := abs_three_le hB hK hdiag x (y + w) z hx hz
  have hb := abs_three_le hB hK hdiag x y z hx hz
  have hc := abs_three_le hB hK hdiag x w z hx hz
  rw [hy] at hb
  rw [hw] at hc
  have hn : ‖y + w‖ ≤ 2 := by linarith [norm_add_le y w]
  have hn2 : ‖y + w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (y + w)]
  have hbnd : 3 * K * ‖y + w‖ ^ 2 ≤ 12 * K := by nlinarith
  rw [he]
  have ht := (abs_sub (B x (y + w) z (y + w) - B x y z y) (B x w z w)).trans
    (add_le_add (abs_sub (B x (y + w) z (y + w)) (B x y z y)) le_rfl)
  linarith

/-- Sectional quadratic bounds control all unit-vector curvature components. -/
theorem abs_apply_le_of_norm_eq_one (hB : IsAlgCurvForm B) {K : ℝ} (hK : 0 ≤ K)
    (hdiag : ∀ x y, |B x y x y| ≤ K * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (x y z w : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : |B x y z w| ≤ 18 * K := by
  have h1 := abs_cyclic_difference_le hB hK hdiag x y z w hx hy hz hw
  have h2 := abs_cyclic_difference_le hB hK hdiag y z x w hy hz hx hw
  have hb := hB.bianchi x y z w
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private theorem apply_smul_all (hB : IsAlgCurvForm B) (a b c d : ℝ) (x y z w : V) :
    B (a • x) (b • y) (c • z) (d • w) = a * b * c * d * B x y z w := by
  have h2 (b : ℝ) (x y z w : V) : B x (b • y) z w = b * B x y z w := by
    rw [hB.anti_first, hB.smul_left, hB.anti_first y x]
    ring
  have h3 (c : ℝ) (x y z w : V) : B x y (c • z) w = c * B x y z w := by
    rw [hB.pair_swap, hB.smul_left, hB.pair_swap z w]
  have h4 (d : ℝ) (x y z w : V) : B x y z (d • w) = d * B x y z w := by
    rw [hB.anti_last, h3, hB.anti_last x y w z]
    ring
  rw [hB.smul_left, h2, h3, h4]
  ring

/-- A bound on sectional quadratic values controls the full multilinear
curvature form, without a dimension or inner-product compatibility assumption. -/
theorem abs_apply_le_of_sectional_bound (hB : IsAlgCurvForm B) {K : ℝ} (hK : 0 ≤ K)
    (hdiag : ∀ x y, |B x y x y| ≤ K * ‖x‖ ^ 2 * ‖y‖ ^ 2) (x y z w : V) :
    |B x y z w| ≤ 18 * K * ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖ := by
  by_cases hx : x = 0
  · subst x
    have he := apply_smul_all hB 0 1 1 1 (0 : V) y z w
    simpa using he
  by_cases hy : y = 0
  · subst y
    have he := apply_smul_all hB 1 0 1 1 x (0 : V) z w
    have hzero : B x 0 z w = 0 := by simpa using he
    simp [hzero]
  by_cases hz : z = 0
  · subst z
    have he := apply_smul_all hB 1 1 0 1 x y (0 : V) w
    have hzero : B x y 0 w = 0 := by simpa using he
    simp [hzero]
  by_cases hw : w = 0
  · subst w
    have he := apply_smul_all hB 1 1 1 0 x y z (0 : V)
    have hzero : B x y z 0 = 0 := by simpa using he
    simp [hzero]
  have he := apply_smul_all hB ‖x‖ ‖y‖ ‖z‖ ‖w‖
    (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) (‖z‖⁻¹ • z) (‖w‖⁻¹ • w)
  simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul] at he
  have hb := abs_apply_le_of_norm_eq_one hB hK hdiag
    (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) (‖z‖⁻¹ • z) (‖w‖⁻¹ • w)
    (norm_smul_inv_norm hx) (norm_smul_inv_norm hy)
    (norm_smul_inv_norm hz) (norm_smul_inv_norm hw)
  have hp : 0 ≤ ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖ := by positivity
  calc
    |B x y z w| = (‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) *
        |B (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) (‖z‖⁻¹ • z) (‖w‖⁻¹ • w)| := by
      conv_lhs => rw [he, abs_mul, abs_of_nonneg hp]
    _ ≤ (‖x‖ * ‖y‖ * ‖z‖ * ‖w‖) * (18 * K) := mul_le_mul_of_nonneg_left hb hp
    _ = 18 * K * ‖x‖ * ‖y‖ * ‖z‖ * ‖w‖ := by ring

section Core
variable {W : Type*} [AddCommGroup W] [Module ℝ W] {A : W → W → W → W → ℝ}

/-- The same curvature estimate in an explicit positive inner-product core.
This interface does not identify a manifold model norm with a geometric norm. -/
theorem abs_apply_le_of_core_sectional_bound (hA : IsAlgCurvForm A)
    (c : InnerProductSpace.Core ℝ W) {K : ℝ} (hK : 0 ≤ K)
    (hdiag : ∀ x y, |A x y x y| ≤ K * c.inner x x * c.inner y y) (x y z w : W) :
    |A x y z w| ≤ 18 * K * Real.sqrt (c.inner x x) * Real.sqrt (c.inner y y) *
      Real.sqrt (c.inner z z) * Real.sqrt (c.inner w w) := by
  let _ := c.toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ W)
  have hn (v : W) : ‖v‖ = Real.sqrt (c.inner v v) := norm_eq_sqrt_real_inner v
  have hs (v : W) : ‖v‖ ^ 2 = c.inner v v := (real_inner_self_eq_norm_sq v).symm
  simpa only [hn] using abs_apply_le_of_sectional_bound hA hK
    (fun u v => by simpa only [hs] using hdiag u v) x y z w

end Core

end DifferentialGeometry.Geometry.Curvature.IsAlgCurvForm
