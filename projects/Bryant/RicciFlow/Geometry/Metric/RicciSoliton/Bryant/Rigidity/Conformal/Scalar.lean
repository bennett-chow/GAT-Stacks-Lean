/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.ConformalScalar
import Mathlib.Analysis.Calculus.Deriv.Shift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Conformal.Coefficient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus

/-! # Conformal scalar curvature for a normalized four-dimensional steady soliton

The convention here is Ric = Hess f. A smooth exponent depending on the potential
gives a scalar-curvature expression affine in the original scalar curvature.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

omit [SigmaCompactSpace M] in
/-- The dimension-four conformal scalar formula for an exponent evaluated at the potential. -/
theorem SteadySolitonEquations.scalar_conformal_profile (h : SteadySolitonEquations g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y))
      (hφ.contMDiff.comp f.contMDiff)) x =
    Real.exp (-(2 * φ (f x))) *
      (metricScalarAt g x * (1 - 6 * deriv φ (f x)) -
        6 * (deriv (deriv φ) (f x) + deriv φ (f x) ^ 2) * (1 - metricScalarAt g x)) := by
  have hgrad := gradFun_comp g (hφ.differentiable (by simp) (f x))
    (f.contMDiff.mdifferentiable (by simp) x)
  have hnorm := h.hamilton x
  rw [metricScalarAt_conformalMetric, hgrad, h.laplacian_profile hφ]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show Module.finrank ℝ (Euc 4) = 4 from finrank_euclideanSpace_fin,
    show g.inner x (gradFun g f x) (gradFun g f x) = 1 - metricScalarAt g x by linarith]
  norm_num
  ring

theorem NormalizedSmoothSoliton.scalar_conformal_profile (h : NormalizedSmoothSoliton g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y))
      (hφ.contMDiff.comp f.contMDiff)) x =
    Real.exp (-(2 * φ (f x))) *
      (metricScalarAt g x * (1 - 6 * deriv φ (f x)) -
        6 * (deriv (deriv φ) (f x) + deriv φ (f x) ^ 2) * (1 - metricScalarAt g x)) :=
  h.toChart.toSteadySolitonEquations.scalar_conformal_profile hφ x

/-- A flat reference with scalar value F factors the transformed scalar around F. -/
theorem conformal_scalar_factorization (R F v v' : ℝ)
    (hflat : 6 * (1 - F) * (v' + v ^ 2) = F * (1 - 6 * v)) :
    R * (1 - 6 * v) - 6 * (v' + v ^ 2) * (1 - R) =
      (1 - 6 * v + 6 * (v' + v ^ 2)) * (R - F) := by
  linarith only [hflat]

omit [SigmaCompactSpace M] in
/-- At every nonnegative shift the scalar defect factors against the *same* translated
profile that defines the metric. The reference flatness identity is in potential coordinates. -/
theorem PositiveSolitonChart.scalar_conformal_shift_eq (h : PositiveSolitonChart g f)
    {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y + c))
      ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) x =
    Real.exp (-(2 * φ (f x + c))) *
      (1 - 6 * deriv φ (f x + c) + 6 * (deriv (deriv φ) (f x + c) + deriv φ (f x + c) ^ 2)) *
      (metricScalarAt g x - B (f x + c)) := by
  have hshift : ContDiff ℝ ∞ (fun z => φ (z + c)) := hφ.comp (contDiff_id.add contDiff_const)
  rw [h.toSteadySolitonEquations.scalar_conformal_profile hshift]
  have he : deriv (fun z => φ (z + c)) = fun z => deriv φ (z + c) :=
    funext (deriv_comp_add_const φ c)
  rw [he, deriv_comp_add_const]
  rw [conformal_scalar_factorization _ _ _ _ (hflat _ (add_nonneg (h.potential_nonneg x) hc)),
    mul_assoc]

theorem NormalizedSmoothSoliton.scalar_conformal_shift_eq (h : NormalizedSmoothSoliton g f)
    {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (x : M) :
    metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y + c))
      ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) x =
    Real.exp (-(2 * φ (f x + c))) *
      (1 - 6 * deriv φ (f x + c) + 6 * (deriv (deriv φ) (f x + c) + deriv φ (f x + c) ^ 2)) *
      (metricScalarAt g x - B (f x + c)) :=
  h.toChart.scalar_conformal_shift_eq hφ hflat hc x

omit [SigmaCompactSpace M] in
/-- The sign required at the mass theorem follows pointwise from scalar comparison,
including at points lying over the Bryant tip. -/
theorem PositiveSolitonChart.scalar_conformal_shift_nonneg_iff (h : PositiveSolitonChart g f)
    {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB0 : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ z, 0 < z → B z < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (x : M) :
    0 ≤ metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y + c))
      ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) x ↔
      B (f x + c) ≤ metricScalarAt g x := by
  rw [h.scalar_conformal_shift_eq hφ hflat hc]
  have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
  have hA := conformal_coefficient_pos hB0 hB' hB (hd.differentiable (by simp))
    (hdd.differentiable (by simp) 0) hflat (add_nonneg (h.potential_nonneg x) hc)
  rw [mul_nonneg_iff_of_pos_left (mul_pos (Real.exp_pos _) hA), sub_nonneg]

theorem NormalizedSmoothSoliton.scalar_conformal_shift_nonneg_iff (h : NormalizedSmoothSoliton g f)
    {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB0 : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ z, 0 < z → B z < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (x : M) :
    0 ≤ metricScalarAt (conformalMetricOfContDiff g (fun y => φ (f y + c))
      ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) x ↔
      B (f x + c) ≤ metricScalarAt g x :=
  h.toChart.scalar_conformal_shift_nonneg_iff hφ hB0 hB' hB hflat hc x

end BryantBlueprint
