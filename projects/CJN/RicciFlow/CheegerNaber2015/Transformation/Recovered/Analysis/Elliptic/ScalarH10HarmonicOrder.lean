/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScalarH10WeakMaximum
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Canonical harmonic comparison from ordered compact boundary data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Tensor0SBundle
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Ordered actual compact Lipschitz boundary data and canonical weak supersolutions
control the original harmonic representative in its H1_0 boundary class. -/
theorem scalarH10_ae_le_of_ordered_harmonic_boundary_data
    (g : SmoothRiemannianMetric I M) (U : Set M)
    {C : ℝ} (hC : 0 ≤ C)
    (hcoercive : ∀ w ∈ scalarH10 g U,
      ‖w‖ ^ 2 ≤ C * ‖tensorCovGradL2Compl g 0 0 w‖ ^ 2)
    {f₀ f : M → ℝ} {L₀ L : ℝ≥0}
    (hf₀ : ∀ x y, edist (f₀ x) (f₀ y) ≤ (L₀ : ℝ≥0∞) * riemannianEDistOf g x y)
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc₀ : HasCompactSupport f₀) (hc : HasCompactSupport f)
    (horder : ∀ x ∉ U, f₀ x ≤ f x)
    (u₀ u v : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f₀)
    (hrep : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (htrace : u - u₀ ∈ scalarH10 g U)
    (hhar : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      ⟪tensorCovGradL2Compl g 0 0 u,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ = 0)
    (hsuper : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      0 ≤ ⟪tensorCovGradL2Compl g 0 0 v,
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      tensorH1ScalarLpNoncompact g u x ≤ tensorH1ScalarLpNoncompact g v x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hsub : ∀ x y, edist (f₀ x - f x) (f₀ y - f y) ≤
      ((L₀ + L : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y :=
    (show LipschitzWith L₀ f₀ from hf₀).sub (show LipschitzWith L f from hf)
  have hdiff : (tensorH1ScalarLpNoncompact g (u₀ - v) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => f₀ x - f x) := by
    rw [map_sub]
    filter_upwards [hrep₀, hrep, Lp.coeFn_sub
      (tensorH1ScalarLpNoncompact g u₀) (tensorH1ScalarLpNoncompact g v)] with x hx₀ hx hxsub
    rw [hxsub]
    change tensorH1ScalarLpNoncompact g u₀ x - tensorH1ScalarLpNoncompact g v x = _
    rw [hx₀, hx]
  let w : scalarH10 g U := ⟨u - u₀, htrace⟩
  have heq : u₀ - v + (w : TensorH1Compl g 0 0) = u - v := by dsimp only [w]; abel
  have hweak : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      (∀ x, 0 ≤ TensorRSField.scalar0 T.toCcTensor.toSection x) →
      ⟪tensorCovGradL2Compl g 0 0 (u₀ - v + w),
        tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 T)⟫_ℝ ≤ 0 := by
    intro T hTs hT0
    rw [heq, map_sub, inner_sub_left, hhar T hTs, zero_sub]
    exact neg_nonpos.mpr (hsuper T hTs hT0)
  have hle := scalarH10_lipschitz_datum_ae_nonpos_of_compact_tests g U hC hcoercive
    hsub (hc₀.sub hc) (fun x hx => sub_nonpos.mpr (horder x hx)) (u₀ - v) hdiff w hweak
  rw [heq, map_sub] at hle
  filter_upwards [hle, Lp.coeFn_sub (tensorH1ScalarLpNoncompact g u)
    (tensorH1ScalarLpNoncompact g v)] with x hx hxsub
  rw [hxsub] at hx
  exact sub_nonpos.mp hx
end DifferentialGeometry
