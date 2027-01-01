/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CoordinateBoundaryFirstVariation

/-! Green's identity on the coordinate family from the actual first variations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {k : ℕ}

/-- Coordinate first variations imply the full mixed Green identity for smooth
coordinate functions when the first function vanishes on the prescribed collar.
No identification of the general Sobolev differential is assumed. -/
theorem integral_coordinate_gradient_pairing_eq_neg_laplacian
    (Q : C(X, EuclideanSpace ℝ (Fin k))) (p : X) (r : ℝ)
    (hfirst : ∀ η : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 η →
      (∀ᵐ x ∂μ, r ≤ dist x p → η (Q x) = 0) →
      ∀ j : Fin k, (∫ x, fderiv ℝ η (Q x) (EuclideanSpace.single j 1) ∂μ) = 0)
    {ψ φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hzero : ∀ᵐ x ∂μ, r ≤ dist x p → ψ (Q x) = 0) :
    (∫ x, ∑ j, fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) *
      fderiv ℝ φ (Q x) (EuclideanSpace.single j 1) ∂μ) =
      -(∫ x, ψ (Q x) * ∑ j,
        fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single j 1))
          (Q x) (EuclideanSpace.single j 1) ∂μ) := by
  classical
  let d (j : Fin k) (z : EuclideanSpace ℝ (Fin k)) :=
    fderiv ℝ φ z (EuclideanSpace.single j 1)
  have hd (j : Fin k) : ContDiff ℝ ∞ (d j) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hpair (j : Fin k) : Integrable (fun x =>
      fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * d j (Q x)) μ :=
    ((((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hd j).continuous).comp Q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsecond (j : Fin k) : Integrable (fun x => ψ (Q x) *
      fderiv ℝ (d j) (Q x) (EuclideanSpace.single j 1)) μ :=
    ((hψ.continuous.mul (((hd j).continuous_fderiv (by simp)).clm_apply
      continuous_const)).comp Q.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj (j : Fin k) : (∫ x,
      fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * d j (Q x) ∂μ) =
      -(∫ x, ψ (Q x) * fderiv ℝ (d j) (Q x) (EuclideanSpace.single j 1) ∂μ) := by
    have hη := hfirst (fun z => ψ z * d j z) ((hψ.mul (hd j)).of_le (by simp))
      (by filter_upwards [hzero] with x hx; intro hxr; rw [hx hxr, zero_mul]) j
    have hderiv (x : X) :
        fderiv ℝ (fun z => ψ z * d j z) (Q x) (EuclideanSpace.single j 1) =
          fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) * d j (Q x) +
          ψ (Q x) * fderiv ℝ (d j) (Q x) (EuclideanSpace.single j 1) := by
      rw [fderiv_fun_mul (hψ.differentiable (by simp) (Q x))
        ((hd j).differentiable (by simp) (Q x))]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    simp_rw [hderiv] at hη
    rw [integral_add (hpair j) (hsecond j)] at hη
    linarith
  rw [integral_finsetSum _ (fun j _ => hpair j)]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hsecond j)]
  simpa only [Finset.sum_neg_distrib] using Finset.sum_congr rfl (fun j _ => hj j)
end MeasureTheory
