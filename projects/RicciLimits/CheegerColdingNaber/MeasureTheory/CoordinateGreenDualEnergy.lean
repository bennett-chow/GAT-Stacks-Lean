/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Exact variational lower tests supplied by canonical coordinate Green coefficients. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace
namespace MeasureTheory

/-- Canonical joint Green coefficients give the sharp smooth-coordinate dual
energy inequality, with no factor depending on the number of coordinates. -/
theorem coordinate_green_dual_energy_le
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (j : Y → Z) (hj : Continuous j)
    {k : ℕ} {Q : Z → EuclideanSpace ℝ (Fin k)} (hQ : Continuous Q)
    (f : Lp ℝ 2 μ) (w : Fin k → Lp ℝ 2 ν) {A : ℝ}
    (hw : ∑ α, ‖w α‖ ^ 2 ≤ A)
    (hGreen : ∀ α, ∀ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ φ →
      (∫ z, w α z * φ (Q z) ∂ν) =
        -(∫ y, f y * fderiv ℝ φ (Q (j y)) (EuclideanSpace.single α 1) ∂μ))
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    2 * (-∫ y, f y * (∑ α,
      fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
        (Q (j y)) (EuclideanSpace.single α 1)) ∂μ) -
      (∫ z, ∑ α, (fderiv ℝ ψ (Q z) (EuclideanSpace.single α 1)) ^ 2 ∂ν) ≤ A := by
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
  have hbound (α : Fin k) : 2 * inner ℝ (w α) (dL α) - ‖dL α‖ ^ 2 ≤ ‖w α‖ ^ 2 := by
    nlinarith [norm_sub_sq_real (w α) (dL α), sq_nonneg ‖w α - dL α‖]
  have htotal := (Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hbound α)).trans hw
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, henergy] at htotal
  exact htotal
end MeasureTheory
