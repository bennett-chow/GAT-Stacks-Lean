/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset
import Mathlib.Analysis.Normed.Operator.Extend

/-! Actual scalar L2 representatives of the canonical tensor completion. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual compact scalar tensor sections map to their scalar L2 classes. -/
def scalarCcToLpNoncompact (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  LinearMap.mkContinuous
    { toFun := fun S => (SmoothCcTensor.memLp_scalar0 g S 2).toLp
        (TensorRSField.scalar0 S.toSection)
      map_add' := by
        intro S T
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S + T) 2),
          MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S 2),
          MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g T 2),
          Lp.coeFn_add ((SmoothCcTensor.memLp_scalar0 g S 2).toLp _)
            ((SmoothCcTensor.memLp_scalar0 g T 2).toLp _)] with x hst hs ht hadd
        rw [hst, hadd]
        dsimp only [Pi.add_apply]
        rw [hs, ht]
        simp only [SmoothCcTensor.toSection_add, TensorRSField.scalar0_add, Pi.add_apply]
      map_smul' := by
        intro c S
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (c • S) 2),
          MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S 2),
          Lp.coeFn_smul c ((SmoothCcTensor.memLp_scalar0 g S 2).toLp _)] with x hc hs hsm
        change _ = (↑↑(c • (SmoothCcTensor.memLp_scalar0 g S 2).toLp _) : M → ℝ) x
        rw [hc, hsm]
        dsimp only [Pi.smul_apply]
        rw [hs]
        simp only [SmoothCcTensor.toSection_smul, TensorRSField.scalar0_smul, Pi.smul_apply] }
    1 (fun S => by
      change ‖(SmoothCcTensor.memLp_scalar0 g S 2).toLp _‖ ≤ 1 * ‖S‖
      rw [Lp.norm_toLp, one_mul]
      exact (SmoothCcTensor.norm_eq_scalar0_eLpNorm g S).symm.le)

/-- The compact-section scalar identification preserves the actual L2 norm. -/
theorem scalarCcToLpNoncompact_norm
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    ‖scalarCcToLpNoncompact g S‖ = ‖S‖ := by
  change ‖(SmoothCcTensor.memLp_scalar0 g S 2).toLp _‖ = ‖S‖
  rw [Lp.norm_toLp]
  exact (SmoothCcTensor.norm_eq_scalar0_eLpNorm g S).symm

/-- A canonical tensor L2 element has an actual scalar L2 class, without global
compactness or finite volume. The map is the continuous extension from sections. -/
def tensorScalarToLpNoncompact (g : SmoothRiemannianMetric I M) :
    TensorL2 0 0 g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (scalarCcToLpNoncompact g).extend SmoothCcTensor.toL2

/-- The extension agrees with the actual scalar representative on every compact
smooth tensor section. -/
theorem tensorScalarToLpNoncompact_toL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    tensorScalarToLpNoncompact g (SmoothCcTensor.toL2 S) =
      (SmoothCcTensor.memLp_scalar0 g S 2).toLp (TensorRSField.scalar0 S.toSection) := by
  change (scalarCcToLpNoncompact g).extend SmoothCcTensor.toL2
    (SmoothCcTensor.toL2 S) = scalarCcToLpNoncompact g S
  apply ContinuousLinearMap.extend_eq _ SmoothCcTensor.denseRange_toL2
  change IsUniformInducing (UniformSpace.Completion.toComplL :
    SmoothCcTensor g 0 0 →L[ℝ] UniformSpace.Completion (SmoothCcTensor g 0 0))
  exact UniformSpace.Completion.isUniformInducing_coe (SmoothCcTensor g 0 0)

/-- The completed scalar identification is an isometry on norms. -/
theorem tensorScalarToLpNoncompact_norm
    (g : SmoothRiemannianMetric I M) (u : TensorL2 0 0 g) :
    ‖tensorScalarToLpNoncompact g u‖ = ‖u‖ := by
  have hclosed : IsClosed {u : TensorL2 0 0 g |
      ‖tensorScalarToLpNoncompact g u‖ = ‖u‖} :=
    isClosed_eq (tensorScalarToLpNoncompact g).continuous.norm continuous_norm
  apply isClosed_property SmoothCcTensor.denseRange_toL2 hclosed ?_ u
  intro S
  rw [tensorScalarToLpNoncompact_toL2, SmoothCcTensor.norm_toL2, Lp.norm_toLp]
  exact (SmoothCcTensor.norm_eq_scalar0_eLpNorm g S).symm
end DifferentialGeometry.Integral.L2
