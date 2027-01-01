/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Scalar realization of rank-zero tensor L²

The native completion of compact smooth rank-zero tensors embeds isometrically
into scalar L² for the same Riemannian volume. Evaluation on the compact smooth
core determines this linear isometry uniquely.
-/

noncomputable section

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def scalar0ToLpLinear (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun S := (SmoothCcTensor.memLp_scalar0 g S 2).toLp
    (TensorRSField.scalar0 S.toSection)
  map_add' S T := by
    simp only [SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
    rfl
  map_smul' c S := by
    simp only [SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul]
    rfl

private def scalar0ToLpIsometry (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 0 →ₗᵢ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  __ := scalar0ToLpLinear g
  norm_map' S := by
    change ‖(SmoothCcTensor.memLp_scalar0 g S 2).toLp
      (TensorRSField.scalar0 S.toSection)‖ = ‖S‖
    rw [Lp.norm_toLp, SmoothCcTensor.norm_eq_scalar0_eLpNorm]

/-- The canonical scalar L² realization of the rank-zero tensor completion. -/
def tensor00ScalarL2Isometry (g : SmoothRiemannianMetric I M) :
    TensorL2 (I := I) (M := M) 0 0 g →ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (scalar0ToLpIsometry g).fromCompletion

/-- The scalar realization agrees with scalar evaluation on compact smooth tensors. -/
theorem tensor00ScalarL2Isometry_toL2 (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) :
    tensor00ScalarL2Isometry g (SmoothCcTensor.toL2 S) =
      (SmoothCcTensor.memLp_scalar0 g S 2).toLp
        (TensorRSField.scalar0 S.toSection) :=
  (scalar0ToLpIsometry g).fromCompletion_apply_coe S

/-- Scalar evaluation on the dense compact smooth core determines a unique linear isometry. -/
theorem exists_unique_tensor00_scalarL2_isometry (g : SmoothRiemannianMetric I M) :
    ∃! J : TensorL2 (I := I) (M := M) 0 0 g →ₗᵢ[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ S : SmoothCcTensor g 0 0,
        J (SmoothCcTensor.toL2 S) =
          (SmoothCcTensor.memLp_scalar0 g S 2).toLp
            (TensorRSField.scalar0 S.toSection) := by
  refine ⟨tensor00ScalarL2Isometry g, tensor00ScalarL2Isometry_toL2 g, ?_⟩
  intro J hJ
  have heq : (J : TensorL2 0 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
      tensor00ScalarL2Isometry g :=
    (SmoothCcTensor.denseRange_toL2 (g := g) (r := 0) (s := 0)).equalizer
      J.continuous (tensor00ScalarL2Isometry g).continuous (by
        funext S
        exact (hJ S).trans (tensor00ScalarL2Isometry_toL2 g S).symm)
  exact DFunLike.ext _ _ (congrFun heq)

end DifferentialGeometry.Integral.L2
