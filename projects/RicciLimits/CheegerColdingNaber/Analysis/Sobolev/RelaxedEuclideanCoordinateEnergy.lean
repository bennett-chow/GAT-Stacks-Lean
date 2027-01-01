/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSmoothCoordinateEnergy
import CheegerColdingNaber.Analysis.Sobolev.RelaxedCoordinateEnergy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The proved Euclidean coordinate minima supply exact nonlinear coordinate energy. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {k : ℕ}

/-- Unit Euclidean coordinate combinations give the actual constant minimal
slope for every continuous linear functional of the full coordinate map. -/
theorem linear_minima_of_euclidean_unit_coordinate_minima
    (F : C(X, EuclideanSpace ℝ (Fin k)))
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :
    IsMinimalRelaxedSlope μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp F.continuous⟩)
      ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)) := by
  classical
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm ℓ
  let C (α : Fin k) : C(X, ℝ) :=
    ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩
  let U (α : Fin k) := ContinuousMap.toLp 2 μ ℝ (C α)
  have hpair (x : X) : (∑ α, v α * F x α) = ℓ (F x) := by
    have hh := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := F x) (y := ℓ)
    simpa only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using hh
  have heqf : (∑ α, v α • U α) = ContinuousMap.toLp 2 μ ℝ
      ⟨ℓ ∘ F, ℓ.continuous.comp F.continuous⟩ := by
    calc
      _ = ContinuousMap.toLp 2 μ ℝ (∑ α, v α • C α) := by
        simp only [map_sum, map_smul, U]
      _ = _ := by
        congr 1
        ext x
        simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
        exact hpair x
  have hnorm : Real.sqrt (∑ α, v α ^ 2) = ‖ℓ‖ := by
    have hh := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.norm_map ℓ
    simpa only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using hh
  have hh := isMinimalRelaxedSlope_sum_of_unit U hunit (fun α => v α)
  simpa only [heqf, hnorm] using hh

/-- The C1 Euclidean coordinate family has its exact canonical relaxed
energy once the original unit coordinate minima have been proved. -/
theorem relaxedSlopeEnergy_c1_of_euclidean_unit_coordinate_minima
    (F : C(X, EuclideanSpace ℝ (Fin k))) (hF : LipschitzWith 1 F)
    (hunit : ∀ c : Fin k → ℝ, (∑ α, c α ^ 2) = 1 →
      IsMinimalRelaxedSlope μ
        (∑ α, c α • ContinuousMap.toLp 2 μ ℝ
          ⟨fun x => F x α, (EuclideanSpace.proj α).continuous.comp F.continuous⟩)
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    relaxedSlopeEnergy μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp F.continuous⟩) =
        ENNReal.ofReal (∫ x, ‖fderiv ℝ ψ (F x)‖ ^ 2 ∂μ) :=
  relaxedSlopeEnergy_c1_coordinate_composition hF
    (linear_minima_of_euclidean_unit_coordinate_minima F hunit) hψ
end MeasureTheory
