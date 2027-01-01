import Continuation.SignatureTensorH1.All

/-! Consumers of the original energy completion and its actual L2 map. -/
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    ‖smoothToTensorH1Compl g r s S‖ ^ 2 =
      ‖TensorH1ComplToTensorL2 g r s (smoothToTensorH1Compl g r s S)‖ ^ 2 +
        ∫ x, tensorCovDerivPointwiseInner g r s S.toCcTensor S.toCcTensor x
          ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, SmoothCcTensorH1.norm_sq_eq_inner_self,
    SmoothCcTensor.norm_sq_eq_inner_self, tensorH1Inner_def]

example (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s)
    (h : smoothToTensorH1Compl g r s S = 0) : S.toCcTensor.toSection = 0 := by
  have hz : S = 0 := (smoothToTensorH1Compl_injective g r s)
    (h.trans (map_zero (smoothToTensorH1Compl g r s)).symm)
  rw [hz, SmoothCcTensorH1.toCcTensor_zero, SmoothCcTensor.toSection_zero]

example (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    DenseRange (TensorH1ComplToTensorL2 g r s) ∧
      ∀ u v : TensorH1Compl g r s,
        ‖TensorH1ComplToTensorL2 g r s u - TensorH1ComplToTensorL2 g r s v‖ ≤ ‖u - v‖ := by
  refine ⟨TensorH1ComplToTensorL2_denseRange g r s, fun u v => ?_⟩
  rw [← map_sub]
  exact TensorH1ComplToTensorL2_norm_le g r s (u - v)
