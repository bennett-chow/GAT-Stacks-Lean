/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarCompletion
import RicciFlow.Analysis.Integration.L2.ScalarLift

/-!
# Scalar L² equivalence for the rank-zero tensor completion

Compact smooth scalar functions have canonical tensor lifts. Their dense image
in scalar L² lies in the closed range of the native completion isometry, which
therefore gives a linear isometric equivalence for the same Riemannian volume.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- Use the native Borel measurable structure on the manifold. -/
private local instance : MeasurableSpace M := borel M
/-- The local measurable structure is the native Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical rank-zero tensor realization reaches every scalar L² class. -/
theorem tensor00ScalarL2Isometry_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (tensor00ScalarL2Isometry g) := by
  have hd : Dense (range (tensor00ScalarL2Isometry g)) := by
    apply Dense.mono ?_
      (compactlySupportedSmoothFunctions_dense_image_in_Lp (p := 2) g (by norm_num))
    rintro u ⟨f, rfl⟩
    refine ⟨SmoothCcTensor.toL2
      (SmoothCcTensor.ofScalar g f.1 f.1.contMDiff f.2), ?_⟩
    rw [tensor00ScalarL2Isometry_toL2]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x =>
      congrFun (SmoothCcTensor.scalar0_ofScalar g f.1 f.1.contMDiff f.2) x
  have hc : IsClosed (range (tensor00ScalarL2Isometry g)) :=
    (tensor00ScalarL2Isometry g).isometry.isClosedEmbedding.isClosed_range
  intro u
  change u ∈ range (tensor00ScalarL2Isometry g)
  rw [← hc.closure_eq]
  exact hd u

/-- The native rank-zero tensor completion is canonically scalar L². -/
def tensor00ScalarL2Equiv (g : SmoothRiemannianMetric I M) :
    TensorL2 (I := I) (M := M) 0 0 g ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  LinearIsometryEquiv.ofSurjective (tensor00ScalarL2Isometry g)
    (tensor00ScalarL2Isometry_surjective g)

/-- The equivalence has exactly the previously defined canonical forward map. -/
@[simp] theorem tensor00ScalarL2Equiv_toLinearIsometry (g : SmoothRiemannianMetric I M) :
    (tensor00ScalarL2Equiv g).toLinearIsometry = tensor00ScalarL2Isometry g := rfl

end DifferentialGeometry.Integral.L2
