/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CoordinateBoundaryFirstVariation

/-! Integration by parts for each ordinary coordinate derivative. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory

/-- The actual first variations give integration by parts for each coordinate,
including two C1 factors and an almost-everywhere outer-collar condition. -/
theorem integral_coordinate_partial_mul_eq_neg_mul_partial
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {k : ℕ}
    (Q : C(X, EuclideanSpace ℝ (Fin k))) (p : X) (r : ℝ)
    (hfirst : ∀ η : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 η →
      (∀ᵐ x ∂μ, r ≤ dist x p → η (Q x) = 0) →
      ∀ j : Fin k, (∫ x, fderiv ℝ η (Q x) (EuclideanSpace.single j 1) ∂μ) = 0)
    {ψ φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hφ : ContDiff ℝ 1 φ)
    (hzero : ∀ᵐ x ∂μ, r ≤ dist x p → ψ (Q x) = 0) (j : Fin k) :
    (∫ x, fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * φ (Q x) ∂μ) =
      -(∫ x, ψ (Q x) * fderiv ℝ φ (Q x) (EuclideanSpace.single j 1) ∂μ) := by
  have hη := hfirst (fun z => ψ z * φ z) (hψ.mul hφ)
    (by filter_upwards [hzero] with x hx; intro hxr; rw [hx hxr, zero_mul]) j
  have hderiv (x : X) :
      fderiv ℝ (fun z => ψ z * φ z) (Q x) (EuclideanSpace.single j 1) =
        fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * φ (Q x) +
        ψ (Q x) * fderiv ℝ φ (Q x) (EuclideanSpace.single j 1) := by
    rw [fderiv_fun_mul (hψ.differentiable (by norm_num) (Q x))
      (hφ.differentiable (by norm_num) (Q x))]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hleft : Integrable (fun x =>
      fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * φ (Q x)) μ :=
    ((((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      hφ.continuous).comp Q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hright : Integrable (fun x =>
      ψ (Q x) * fderiv ℝ φ (Q x) (EuclideanSpace.single j 1)) μ :=
    ((hψ.continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const)).comp Q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hderiv] at hη
  rw [integral_add hleft hright] at hη
  linarith
end MeasureTheory
