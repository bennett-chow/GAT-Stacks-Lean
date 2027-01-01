/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscChartLift

/-! # A bounded cofactor operator in complex coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The holomorphic numerator of the projection differential,
computed without dividing by the denominator section. -/
def nativeDiscNumerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : E → ℂ) (b : E → E) (x : E) : E →L[ℂ] E :=
  s x • fderiv ℂ b x - (fderiv ℂ s x).smulRight (b x)

/-- A uniform cofactor bound on a bounded operator ball,
including operators with zero determinant. -/
def nativeDiscCofactorContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (C : ℝ), ∃ A : ℝ, 0 < A ∧ ∀ W : E →L[ℂ] E, ‖W‖ ≤ C →
      ∃ B : E →L[ℂ] E, ‖B‖ ≤ A ∧ ∀ v, B (W v) = W.det • v

/-- Conjugate the polynomial matrix adjugate into the original
space. Only compactness of the bounded operator ball is needed. -/
theorem native_disc_cofactor : nativeDiscCofactorContract := by
  intro E _ _ _ C
  let e := Module.finBasis ℂ E
  let J := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixAlgEquiv e)
  let B := fun W : E →L[ℂ] E => J.symm (J W).adjugate
  have hj : Continuous J := J.toLinearMap.continuous_of_finiteDimensional
  have hj' : Continuous J.symm := J.symm.toLinearMap.continuous_of_finiteDimensional
  have hc : Continuous B := hj'.comp hj.matrix_adjugate
  let : ProperSpace (E →L[ℂ] E) := FiniteDimensional.proper ℂ _
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E →L[ℂ] E) C).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 A, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro W hw
  refine ⟨B W, (hA W (by simpa only [mem_closedBall, dist_zero_right] using hw)).trans
    (le_max_right _ _), ?_⟩
  have hd : (J W).det = W.det := LinearMap.det_toMatrix e W.toLinearMap
  have he : B W * W = W.det • (1 : E →L[ℂ] E) := by
    apply J.injective
    unfold B
    rw [map_mul, J.apply_symm_apply, Matrix.adjugate_mul, hd, map_smul, map_one]
  exact fun v => congrArg (fun H : E →L[ℂ] E => H v) he

end DifferentialGeometry.PDE.RicciFlow
end
