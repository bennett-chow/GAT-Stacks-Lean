/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.PlanarSignDerivative
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-! The all-test line identity in the canonical Euclidean plane. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EuclideanSpace
/-- All compact C1 tests in the canonical Euclidean plane detect twice the
coordinate line measure in the derivative of the coordinate sign. -/
theorem integral_stepSign_mul_fderiv_coord_eq_line
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    (∫ z : EuclideanSpace ℝ (Fin 2), (if z 0 ≤ 0 then (-1 : ℝ) else 1) *
      fderiv ℝ φ z (EuclideanSpace.single 0 1)) =
      -2 * ∫ y : ℝ, φ (EuclideanSpace.single 1 y) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hmp : MeasurePreserving e :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let Φ : ℝ × ℝ → ℝ := fun z => φ (e.symm z)
  have hΦ : ContDiff ℝ 1 Φ := hφ.comp e.symm.contDiff
  have hΦK : HasCompactSupport Φ :=
    hK.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding
  have hmain := integral_stepSign_mul_fderiv_fst_eq_line Φ hΦ hΦK
  have he0 : e.symm (1, 0) = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> rfl
  have he1 (y : ℝ) : e.symm (0, y) = EuclideanSpace.single 1 y := by
    ext i
    fin_cases i <;> rfl
  have hder (z : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ Φ (e z) (1, 0) = fderiv ℝ φ z (EuclideanSpace.single 0 1) := by
    have hh := ((hφ.differentiable one_ne_zero (e.symm (e z))).hasFDerivAt.comp (e z)
      e.symm.hasFDerivAt).fderiv
    change fderiv ℝ Φ (e z) = (fderiv ℝ φ (e.symm (e z))).comp e.symm.toContinuousLinearMap at hh
    rw [hh, ContinuousLinearMap.comp_apply, e.symm_apply_apply]
    change fderiv ℝ φ z (e.symm (1, 0)) = _
    rw [he0]
  have hint := hmp.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : ℝ × ℝ => (if z.1 ≤ 0 then (-1 : ℝ) else 1) * fderiv ℝ Φ z (1, 0))
  have hc : (fun z : EuclideanSpace ℝ (Fin 2) =>
      (if (e z).1 ≤ 0 then (-1 : ℝ) else 1) * fderiv ℝ Φ (e z) (1, 0)) =
      (fun z => (if z 0 ≤ 0 then (-1 : ℝ) else 1) *
        fderiv ℝ φ z (EuclideanSpace.single 0 1)) := by
    funext z
    rw [hder]
    rfl
  rw [hc] at hint
  rw [hint, hmain]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by simp only [Φ, he1]
end EuclideanSpace
