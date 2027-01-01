/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10OrderedTests
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphOrder
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactH1ThresholdEnergy

/-! Weak maximum principle for intrinsic compact-test H1_0 domains. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous real functional nonpositive on every nonnegative compact
smooth test remains nonpositive on every actual nonnegative H1_0 test. -/
theorem scalarH10_linear_le_of_nonnegative_smooth_tests
    (g : SmoothRiemannianMetric I M) (U : Set M)
    (l : TensorH1Compl g 0 0 →L[ℝ] ℝ)
    (hl : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      l (smoothToTensorH1Compl g 0 0 T) ≤ 0)
    (u : scalarH10 g U)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ tensorH1ScalarLpNoncompact g u x) : l u ≤ 0 := by
  have hf : ∀ x y : M, edist ((0 : M → ℝ) x) ((0 : M → ℝ) y) ≤
      ((0 : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by simp
  have hzero : (tensorH1ScalarLpNoncompact g (0 : TensorH1Compl g 0 0) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (0 : M → ℝ) := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  obtain ⟨W, C, hWn, hWs, hW0, hWlim⟩ :=
    exists_scalarH10_lipschitz_datum_positive_tests g U hf
      (HasCompactSupport.zero : HasCompactSupport (0 : M → ℝ))
      (by intro x _; exact le_refl 0) 0 hzero u
  let P := scalarH10 g U
  let J : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let V : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (W n),
    smooth_mem_scalarH10 g (hWs n)⟩
  obtain ⟨w, hw, _, hwl⟩ :=
    Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit_le
      J (l.comp P.subtypeL) V hWn hWlim (fun n => hl (W n) (hWs n) (hW0 n))
  have hwu : (w : TensorH1Compl g 0 0) = u := by
    apply tensorH1ScalarLpNoncompact_injective g
    apply Lp.ext
    have hrep := (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ))
      (tensorH1ScalarLpNoncompact g ((0 : TensorH1Compl g 0 0) + u))
    change (J w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] _
    rw [hw]
    filter_upwards [hrep, hu] with x hx hxu
    simpa only [zero_add, Function.comp_def, id_eq, max_eq_left hxu] using hx
  change l (w : TensorH1Compl g 0 0) ≤ 0 at hwl
  rwa [hwu] at hwl
end DifferentialGeometry
