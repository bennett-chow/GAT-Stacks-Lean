/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Lebesgue-preserving longitudinal splittings of Euclidean four-space -/
noncomputable section
open MeasureTheory WithLp
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- Every Euclidean orthonormal frame in three transverse and one longitudinal
dimension induces ordinary product Lebesgue measure on the tests. -/
def longitudinalCoordinates
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
  e.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv _ _ _ _)

theorem longitudinalCoordinates_measurePreserving
    (e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) :
    MeasurePreserving (longitudinalCoordinates e) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) ℝ).comp e.measurePreserving

/-- At least one such frame exists. Precomposition with a linear isometry of
four-space gives all rotations needed to test the weak derivatives. -/
theorem exists_longitudinal_frame : Nonempty
    (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) := by
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)
  have h : Module.finrank ℝ Z = 4 := by
    change Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)) = 4
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
    norm_num
  exact ⟨((stdOrthonormalBasis ℝ Z).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h))).symm⟩

end BryantBlueprint.SphericalEnd
