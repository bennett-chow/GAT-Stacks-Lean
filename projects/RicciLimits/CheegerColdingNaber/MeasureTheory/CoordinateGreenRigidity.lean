/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CoordinateGreenIdentity
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Sharp coordinate energy identifies the canonical joint Green coefficients. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace
namespace MeasureTheory

/-- The equality case of the sharp joint Green estimate identifies every
coefficient with the canonical ordinary coordinate derivative. -/
theorem coordinate_green_coefficients_eq_of_energy_identity
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (j : Y → Z) (hj : Continuous j)
    {k : ℕ} {Q : Z → EuclideanSpace ℝ (Fin k)} (hQ : Continuous Q)
    (f : Lp ℝ 2 μ) (w : Fin k → Lp ℝ 2 ν)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hw : ∑ α, ‖w α‖ ^ 2 ≤ ∫ z, ∑ α,
      (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2 ∂ν)
    (hGreen : ∀ α, ∀ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ φ →
      (∫ z, w α z * φ (Q z) ∂ν) =
        -(∫ y, f y * fderiv ℝ φ (Q (j y)) (EuclideanSpace.single α 1) ∂μ))
    (hidentity : -(∫ y, f y * ∑ α,
      fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
        (Q (j y)) (EuclideanSpace.single α 1) ∂μ) =
      ∫ z, ∑ α, (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2 ∂ν) :
    ∀ α, w α = ContinuousMap.toLp 2 ν ℝ
      ⟨fun z => fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1),
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hQ⟩ := by
  classical
  let D (α : Fin k) (z : EuclideanSpace ℝ (Fin k)) :=
    fderiv ℝ ψ z (EuclideanSpace.single α 1)
  have hD (α : Fin k) : ContDiff ℝ ∞ (D α) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let d (α : Fin k) : C(Z, ℝ) := ⟨D α ∘ Q, (hD α).continuous.comp hQ⟩
  let h (α : Fin k) : C(Y, ℝ) := ⟨fun y =>
    fderiv ℝ (D α) (Q (j y)) (EuclideanSpace.single α 1),
    (((hD α).continuous_fderiv (by simp)).clm_apply continuous_const).comp (hQ.comp hj)⟩
  let dL (α : Fin k) := ContinuousMap.toLp 2 ν ℝ (d α)
  have hpair (α : Fin k) : inner ℝ (w α) (dL α) =
      -inner ℝ f (ContinuousMap.toLp 2 μ ℝ (h α)) := by
    simpa only [dL, inner_continuous_toLp_eq_integral] using! hGreen α (D α) (hD α)
  have hsum : (∑ α, inner ℝ (w α) (dL α)) =
      -(∫ y, f y * (∑ α,
        fderiv ℝ (D α) (Q (j y)) (EuclideanSpace.single α 1)) ∂μ) := by
    simp only [hpair, Finset.sum_neg_distrib]
    congr 1
    rw [← inner_sum, ← map_sum, inner_continuous_toLp_eq_integral]
    simp only [ContinuousMap.sum_apply]
    rfl
  have henergy : (∑ α, ‖dL α‖ ^ 2) =
      ∫ z, ∑ α, (D α (Q z)) ^ 2 ∂ν := by
    simp only [dL, norm_sq_continuous_toLp_eq_integral]
    rw [integral_finsetSum]
    · rfl
    · intro α _
      exact ((d α).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have heq : (∑ α, inner ℝ (w α) (dL α)) = ∑ α, ‖dL α‖ ^ 2 := by
    rw [hsum, henergy]
    exact hidentity
  have hnorm : (∑ α, ‖w α‖ ^ 2) ≤ ∑ α, ‖dL α‖ ^ 2 := by
    rw [henergy]
    exact hw
  have hdifference : (∑ α, ‖w α - dL α‖ ^ 2) =
      (∑ α, ‖w α‖ ^ 2) + (∑ α, ‖dL α‖ ^ 2) -
        2 * ∑ α, inner ℝ (w α) (dL α) := by
    simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have htotal : (∑ α, ‖w α - dL α‖ ^ 2) ≤ 0 := by
    rw [hdifference, heq]
    linarith
  intro α
  have hα : ‖w α - dL α‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun β (_ : β ∈ Finset.univ) => sq_nonneg ‖w β - dL β‖)
      (Finset.mem_univ α)).trans htotal
  have hzero : ‖w α - dL α‖ = 0 := by nlinarith [norm_nonneg (w α - dL α)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
/-- The actual collar first variations and sharp joint energy bound identify
all canonical Green coefficients of a smooth coordinate function. Coordinates
need not be injective; a measure-preserving map handles the limit support. -/
theorem coordinate_green_coefficients_eq_of_first_variation
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (j : Y → Z) (hj : Continuous j)
    (hmap : MeasurePreserving j μ ν)
    {k : ℕ} (Q : C(Z, EuclideanSpace ℝ (Fin k))) (p : Y) (r : ℝ)
    (hfirst : ∀ η : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 η →
      (∀ᵐ x ∂μ, r ≤ dist x p → η (Q (j x)) = 0) →
      ∀ α : Fin k, (∫ x, fderiv ℝ η (Q (j x)) (EuclideanSpace.single α 1) ∂μ) = 0)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hzero : ∀ᵐ x ∂μ, r ≤ dist x p → ψ (Q (j x)) = 0)
    (f : Lp ℝ 2 μ) (hf : f =ᵐ[μ] fun x => ψ (Q (j x)))
    (w : Fin k → Lp ℝ 2 ν)
    (hw : ∑ α, ‖w α‖ ^ 2 ≤ ∫ z, ∑ α,
      (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2 ∂ν)
    (hGreen : ∀ α, ∀ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ φ →
      (∫ z, w α z * φ (Q z) ∂ν) =
        -(∫ y, f y * fderiv ℝ φ (Q (j y)) (EuclideanSpace.single α 1) ∂μ)) :
    ∀ α, w α = ContinuousMap.toLp 2 ν ℝ
      ⟨fun z => fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1),
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp Q.continuous⟩ := by
  apply coordinate_green_coefficients_eq_of_energy_identity ν μ j hj Q.continuous
    f w hψ hw hGreen
  have hlocal := integral_coordinate_gradient_pairing_eq_neg_laplacian
    (Q.comp ⟨j, hj⟩) p r hfirst hψ hψ hzero
  have hrep : (∫ y, f y * ∑ α,
      fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
        (Q (j y)) (EuclideanSpace.single α 1) ∂μ) =
      ∫ y, ψ (Q (j y)) * ∑ α,
        fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
          (Q (j y)) (EuclideanSpace.single α 1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with y hy
    rw [hy]
  rw [hrep]
  have he : Continuous (fun z => ∑ α : Fin k,
      (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2) :=
    continuous_finsetSum _ fun α _ =>
      ((((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp Q.continuous).pow 2)
  calc
    _ = ∫ y, ∑ α : Fin k,
        (fderiv ℝ ψ (Q (j y)) (EuclideanSpace.single α 1)) ^ 2 ∂μ := by
      simpa only [ContinuousMap.comp_apply, pow_two] using! hlocal.symm
    _ = _ := by
      rw [← hmap.map_eq]
      exact (integral_map_of_stronglyMeasurable hj.measurable he.stronglyMeasurable).symm
end MeasureTheory
