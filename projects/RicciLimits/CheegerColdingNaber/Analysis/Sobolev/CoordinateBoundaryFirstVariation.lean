/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedCoordinatePolarization
import Mathlib.Algebra.QuadraticDiscriminant

/-! First variation on the nonlinear coordinate family from actual boundary minimization. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}

/-- A coordinate minimizing the canonical relaxed energy against all boundary
competitors has zero first variation against every C1 coordinate test vanishing
on that collar. This is a restricted test-family statement, not a general
Sobolev differential or full-domain quadraticity assertion. -/
theorem integral_partial_eq_zero_of_coordinate_boundary_minimum
    (Q : C(X, EuclideanSpace ℝ (Fin k))) (hQ : LipschitzWith 1 Q)
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => Q x α, (EuclideanSpace.proj α).continuous.comp Q.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (j : Fin k) (p : X) (r : ℝ)
    (hmin : ∀ f : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, r ≤ dist x p → f x = Q x j) → 1 ≤ relaxedSlopeEnergy μ f)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hzero : ∀ᵐ x ∂μ, r ≤ dist x p → ψ (Q x) = 0) :
    (∫ x, fderiv ℝ ψ (Q x) (EuclideanSpace.single j 1) ∂μ) = 0 := by
  classical
  let d (α : Fin k) (x : X) := fderiv ℝ ψ (Q x) (EuclideanSpace.single α 1)
  have hdcont (α : Fin k) : Continuous (d α) :=
    ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp Q.continuous
  have hdi (α : Fin k) : Integrable (d α) μ :=
    (hdcont α).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsumcont : Continuous (fun x => ∑ α, d α x ^ 2) :=
    continuous_finsetSum _ fun α _ => (hdcont α).pow 2
  have hsumi : Integrable (fun x => ∑ α, d α x ^ 2) μ :=
    hsumcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := ∫ x, ∑ α, d α x ^ 2 ∂μ
  let B := ∫ x, d j x ∂μ
  have hpoly (t : ℝ) : 0 ≤ A * (t * t) + (2 * B) * t + 0 := by
    let Ψ (z : EuclideanSpace ℝ (Fin k)) := z j + t * ψ z
    have hΨ : ContDiff ℝ 1 Ψ :=
      (EuclideanSpace.proj j).contDiff.add (contDiff_const.mul hψ)
    let f := ContinuousMap.toLp 2 μ ℝ ⟨Ψ ∘ Q, hΨ.continuous.comp Q.continuous⟩
    have hf : f =ᵐ[μ] Ψ ∘ Q := ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) _
    have hbd : ∀ᵐ x ∂μ, r ≤ dist x p → f x = Q x j := by
      filter_upwards [hf, hzero] with x hx hz
      intro hxr
      rw [hx]
      change Q x j + t * ψ (Q x) = Q x j
      rw [hz hxr, mul_zero, add_zero]
    have hl := hmin f hbd
    rw [relaxedSlopeEnergy_c1_coordinate_sum Q hQ hunit hΨ] at hl
    have hderiv (x : X) (α : Fin k) :
        fderiv ℝ Ψ (Q x) (EuclideanSpace.single α 1) =
          (if j = α then 1 else 0) + t * d α x := by
      have hh : fderiv ℝ Ψ (Q x) = EuclideanSpace.proj j + t • fderiv ℝ ψ (Q x) :=
        ((EuclideanSpace.proj j).hasFDerivAt.add
          ((hψ.differentiable (by norm_num) (Q x)).hasFDerivAt.const_mul t)).fderiv
      rw [hh]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      change (EuclideanSpace.single α 1) j + t * d α x = _
      rw [PiLp.single_apply]
    have he (x : X) : (∑ α, (fderiv ℝ Ψ (Q x) (EuclideanSpace.single α 1)) ^ 2) =
        1 + 2 * t * d j x + t ^ 2 * ∑ α, d α x ^ 2 := by
      simp only [hderiv]
      calc
        _ = ∑ α, ((if j = α then 1 else 0) +
            2 * t * (if j = α then d α x else 0) + t ^ 2 * d α x ^ 2) := by
          apply Finset.sum_congr rfl
          intro α _
          split_ifs <;> ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
    simp_rw [he] at hl
    have heint : (∫ x, 1 + 2 * t * d j x + t ^ 2 * ∑ α, d α x ^ 2 ∂μ) =
        1 + 2 * t * B + t ^ 2 * A := by
      rw [integral_add (f := fun x => 1 + 2 * t * d j x)
        (g := fun x => t ^ 2 * ∑ α, d α x ^ 2)
        ((integrable_const (1 : ℝ)).add ((hdi j).const_mul (2 * t)))
        (hsumi.const_mul (t ^ 2)),
        integral_add (f := fun _ : X => (1 : ℝ)) (g := fun x => 2 * t * d j x)
          (integrable_const (1 : ℝ)) ((hdi j).const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
      simp [A, B, measureReal_def]
    rw [heint] at hl
    have hn : 0 ≤ 1 + 2 * t * B + t ^ 2 * A := by
      rw [← heint]
      apply integral_nonneg
      intro x
      dsimp only
      rw [← he]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hl' : 1 ≤ 1 + 2 * t * B + t ^ 2 * A :=
      (ENNReal.ofReal_le_ofReal_iff hn).mp (by simpa only [ENNReal.ofReal_one] using hl)
    nlinarith
  have hdisc := discrim_le_zero hpoly
  simp only [discrim, mul_zero, sub_zero] at hdisc
  change B = 0
  nlinarith [sq_nonneg B]
end MeasureTheory
