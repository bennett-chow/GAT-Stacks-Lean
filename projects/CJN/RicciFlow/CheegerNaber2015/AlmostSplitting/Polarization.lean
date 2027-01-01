/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.GramError
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Polarization using the diagonal direction of two coordinate axes

A third almost-unit vector approximates the normalized sum of two coordinate
gradients. Its diagonal length defect, the two original defects, and the
linear-relation error control the mixed Gram entry on the original manifold.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace EuclideanSpace

/-- The sum of distinct Euclidean basis vectors has length √2, so dividing
by √2 gives a unit direction. -/
theorem norm_inv_sqrt_two_smul_add_single {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    ‖(Real.sqrt 2)⁻¹ • (single i (1 : ℝ) + single j 1)‖ = 1 := by
  have hi : ⟪single i (1 : ℝ), single j 1⟫_ℝ = 0 := by
    simp [EuclideanSpace.inner_single_left, hij]
  have hsq : ‖single i (1 : ℝ) + single j 1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hi]
    norm_num
  have he : Real.sqrt 2 = ‖single i (1 : ℝ) + single j 1‖ :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
      ((Real.sq_sqrt (by norm_num)).trans hsq.symm)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← he,
    inv_mul_cancel₀ (by positivity)]

/-- The directional functional on the diagonal axis is the normalized sum
of the two coordinate functionals. -/
theorem inner_inv_sqrt_two_smul_add_single {k : ℕ} (i j : Fin k)
    (z : EuclideanSpace ℝ (Fin k)) :
    ⟪(Real.sqrt 2)⁻¹ • (single i (1 : ℝ) + single j 1), z⟫_ℝ =
      (Real.sqrt 2)⁻¹ * (z i + z j) := by
  simp only [real_inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left, map_one,
    one_mul]

end EuclideanSpace

namespace DifferentialGeometry

open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A quantitative pointwise polarization inequality in the tangent metric. -/
theorem sq_mixed_gram_le_diagonal_errors (g : SmoothRiemannianMetric I M) (x : M)
    (a b c : TangentSpace I x) {t : ℝ} (ht : 0 ≤ t)
    (ha : Real.sqrt (g.inner x a a) ≤ 2) (hb : Real.sqrt (g.inner x b b) ≤ 2)
    (hc : Real.sqrt (g.inner x c c) ≤ 2)
    (hd : Real.sqrt (g.inner x (a + b - Real.sqrt 2 • c) (a + b - Real.sqrt 2 • c)) ≤ t) :
    (g.inner x a b) ^ 2 ≤ 4 * ((g.inner x a a - 1) ^ 2 + (g.inner x b b - 1) ^ 2 +
      (g.inner x c c - 1) ^ 2 + (4 * t) ^ 2) := by
  let w := a + b - Real.sqrt 2 • c
  let s := Real.sqrt 2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsle : s ≤ 2 := by nlinarith
  have hdot (v : TangentSpace I x) (hv : Real.sqrt (g.inner x v v) ≤ 2) :
      |g.inner x w v| ≤ 2 * t := by
    simpa only [mul_comm t] using (g.abs_metric_inner_le_sqrt_metric_quadratic x w v).trans
      (mul_le_mul hd hv (Real.sqrt_nonneg _) ht)
  have hcc := hdot c hc
  have hc' : |s * g.inner x w c| ≤ 4 * t := by
    rw [abs_mul, abs_of_nonneg hs]
    have hh := mul_le_mul hsle hcc (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  let ea := g.inner x a a - 1
  let eb := g.inner x b b - 1
  let ec := g.inner x c c - 1
  have hid : 2 * g.inner x a b =
      g.inner x w a + g.inner x w b + s * g.inner x w c + 2 * ec - ea - eb := by
    dsimp only [w, ea, eb, ec]
    change 2 * g.inner x a b = g.inner x (a + b - s • c) a + g.inner x (a + b - s • c) b +
      s * g.inner x (a + b - s • c) c + 2 * (g.inner x c c - 1) -
      (g.inner x a a - 1) - (g.inner x b b - 1)
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply,
      smul_apply, smul_eq_mul, g.symm x b a, g.symm x c a, g.symm x c b]
    linear_combination (g.inner x c c) * hs2
  have hab : |g.inner x a b| ≤ |ea| + |eb| + |ec| + 4 * t := by
    obtain ⟨hal, hau⟩ := abs_le.mp (hdot a ha)
    obtain ⟨hbl, hbu⟩ := abs_le.mp (hdot b hb)
    obtain ⟨hcl, hcu⟩ := abs_le.mp hc'
    apply abs_le.mpr
    constructor
    · linarith [le_abs_self ea, le_abs_self eb, neg_le_abs ec, abs_nonneg ea, abs_nonneg eb]
    · linarith [neg_le_abs ea, neg_le_abs eb, le_abs_self ec, abs_nonneg ea, abs_nonneg eb]
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ |ea| + |eb| + |ec| + 4 * t)).mpr hab
  rw [sq_abs] at hsq
  apply hsq.trans
  change (|ea| + |eb| + |ec| + 4 * t) ^ 2 ≤ 4 * (ea ^ 2 + eb ^ 2 + ec ^ 2 + (4 * t) ^ 2)
  nlinarith only [sq_nonneg (|ea| - |eb|), sq_nonneg (|ec| - 4 * t),
    sq_nonneg (|ea| + |eb| - (|ec| + 4 * t)), sq_abs ea, sq_abs eb, sq_abs ec]

end DifferentialGeometry
