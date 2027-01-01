/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationProfile
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.VolumeDichotomy.ScalarRegularity

/-! # Actual heat residual and Gram defect after smooth value truncation -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Value truncation preserves spatial smoothness and makes the coordinate globally bounded. -/
theorem regularityValueTruncation_spatial {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) {m : ℝ} (hm : 0 < m) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => regularityValueTruncation m (u x)) ∧
      ∀ x, |regularityValueTruncation m (u x)| ≤ m * (Real.pi / 2) := by
  exact ⟨(regularityValueTruncation_contDiff m).contMDiff.comp hu,
    fun x => regularityValueTruncation_abs_le hm (u x)⟩

omit [I.Boundaryless] in
/-- The intrinsic spatial gradient energy is multiplied by the square of the
actual scalar derivative of the value truncation. -/
theorem regularityValueTruncation_gradient (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x) {m : ℝ} (hm : 0 < m) :
    normGradSqFun g (fun y => regularityValueTruncation m (u y)) x =
      (regularityValueTruncationSlope m (u x))^2 * normGradSqFun g u x := by
  change g.inner x (gradientFun g (fun y => regularityValueTruncation m (u y)) x)
    (gradientFun g (fun y => regularityValueTruncation m (u y)) x) =
      _ * g.inner x (gradientFun g u x) (gradientFun g u x)
  rw [gradientFun_comp g (regularityValueTruncation_hasDerivAt hm (u x)).differentiableAt hu,
    (regularityValueTruncation_hasDerivAt hm (u x)).deriv]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

omit [I.Boundaryless] in
/-- Exact heat residual for value truncation, using only one spatially smooth
slice and the actual time derivative there. No joint regularity is required. -/
theorem regularityValueTruncation_heat_residual (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita g) g (u t) x) t)
    {J : Set ℝ} (hJ : UniqueDiffWithinAt ℝ J t)
    {m : ℝ} (hm : 0 < m) (x : M) :
    derivWithin (fun s => regularityValueTruncation m (u s x)) J t -
        laplacian (LeviCivita g) g (fun y => regularityValueTruncation m (u t y)) x =
      -regularityValueTruncationSecond m (u t x) * normGradSqFun g (u t) x := by
  have hd := (regularityValueTruncation_hasDerivAt hm (u t x)).comp t (hheat x)
  change HasDerivAt (fun s => regularityValueTruncation m (u s x)) _ t at hd
  rw [hd.hasDerivWithinAt.derivWithin hJ]
  have hfirst : deriv (regularityValueTruncation m) = regularityValueTruncationSlope m :=
    funext fun z => (regularityValueTruncation_hasDerivAt hm z).deriv
  have hsecond : deriv (deriv (regularityValueTruncation m)) (u t x) =
      regularityValueTruncationSecond m (u t x) := by
    rw [hfirst]
    exact (regularityValueTruncationSlope_hasDerivAt m (u t x)).deriv
  rw [laplacian_comp (LeviCivita g) g
    ((regularityValueTruncation_contDiff m).differentiable (by simp))
    (by rw [hfirst]; exact (regularityValueTruncationSlope_hasDerivAt m (u t x)).differentiableAt)
    (fun y => hu.mdifferentiable (by simp) y)
    ((gradientFun_contMDiffAt g hu.contMDiffAt).mdifferentiableAt (by simp)), hsecond, hfirst]
  change _ - (_ + _ * normGradSqFun g (u t) x) = _
  ring

omit [I.Boundaryless] in
/-- Actual residual plus Gram error is at most the old Gram error plus a
bounded weighted gradient-energy loss. This is the input for truncation before
spatial localization and needs no square-integrability of the coordinate. -/
theorem regularityValueTruncation_error_le (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {t : ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ x, HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {J : Set ℝ} (hJ : UniqueDiffWithinAt ℝ J t)
    {m : ℝ} (hm : 0 < m) (x : M) :
    |derivWithin (fun s => regularityValueTruncation m (u s x)) J t -
      laplacian (LeviCivita g) g (fun y => regularityValueTruncation m (u t y)) x| +
      |normGradSqFun g (fun y => regularityValueTruncation m (u t y)) x - 1| ≤
    |normGradSqFun g (u t) x - 1| +
      (2 / m + 1 - (regularityValueTruncationSlope m (u t x))^2) * normGradSqFun g (u t) x := by
  rw [regularityValueTruncation_heat_residual g hu hheat hJ hm x,
    regularityValueTruncation_gradient g (hu.mdifferentiable (by simp) x) hm]
  let e := normGradSqFun g (u t) x
  let d := regularityValueTruncationSlope m (u t x)
  have he : 0 ≤ e := normGradSqFun_nonneg g (u t) x
  have hd := regularityValueTruncationSlope_mem_Icc m (u t x)
  have hd₂ : 0 ≤ 1 - d^2 := by dsimp [d]; nlinarith [hd.1,hd.2]
  have hr : |-regularityValueTruncationSecond m (u t x) * e| ≤ (2 / m) * e := by
    rw [abs_mul,abs_neg,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (regularityValueTruncationSecond_abs_le hm (u t x)) he
  have hg : |d^2 * e - 1| ≤ |e - 1| + (1 - d^2) * e := by
    calc
      _ = |(e - 1) - (1 - d^2) * e| := by congr 1; ring
      _ ≤ |e - 1| + |(1 - d^2) * e| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hd₂ he)]
  change _ + |d^2 * e - 1| ≤ _
  linarith only [hr,hg]

end RicciFlow.VolumeDichotomy
