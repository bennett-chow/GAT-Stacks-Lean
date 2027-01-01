/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionMeanSquare
import CheegerColdingNaber.MeasureTheory.MeanSquareIntegralTransport
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit
import CheegerColdingNaber.MeasureTheory.FiniteMeanSquareSum
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Mean-square convergence of actual energies of smooth coordinate compositions. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- Actual squared Gram convergence and uniform coordinate convergence transport
all continuous ambient weighted gradient pairings of smooth coordinate
compositions through the canonical normalized ball measures. -/
theorem tendsto_coordinate_composition_weighted_pairing
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {k : ℕ}
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, ‖q i x - F (e i x)‖ < ε)
    {ν : ProbabilityMeasure Z}
:
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map
      (show C(riemannianClosedBallOf (g i) (o i) R, Z) from ⟨e i, he i⟩))
      atTop (𝓝 ν) →
    ∀ ψ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ φ →
      ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
        T (e i x) * (g i).inner x (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
          (Geometry.Operator.gradFun (g i) (φ ∘ q i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 (∫ z, T z * (∑ α,
          fderiv ℝ ψ (F z) (EuclideanSpace.single α 1) *
            fderiv ℝ φ (F z) (EuclideanSpace.single α 1)) ∂(ν : Measure Z))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram hμ ψ φ hψ hφ T
  let K (i : ℕ) := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (K i) := fun i =>
    isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  have hU (i : ℕ) : IsOpen (riemannianBallOf (g i) (o i) (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hKU (i : ℕ) : K i ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.le |>.mpr (by linarith))
  have hψq (i : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (ψ ∘ q i)
      (riemannianBallOf (g i) (o i) (2 * R)) :=
    hψ.contMDiff.comp_contMDiffOn (hq i)
  have hφq (i : ℕ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (φ ∘ q i)
      (riemannianBallOf (g i) (o i) (2 * R)) :=
    hφ.contMDiff.comp_contMDiffOn (hq i)
  let f (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
    (g i).inner x (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
      (Geometry.Operator.gradFun (g i) (φ ∘ q i) x),
    ((contMDiffOn_inner_gradFun (g i) (hU i) (hψq i) (hφq i)).continuousOn.mono
      (hKU i)).domRestrict⟩
  let L : C(Z, ℝ) := ⟨fun z => ∑ α,
    fderiv ℝ ψ (F z) (EuclideanSpace.single α 1) *
      fderiv ℝ φ (F z) (EuclideanSpace.single α 1),
    continuous_finsetSum _ fun α _ =>
      (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hF).mul
        (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hF)⟩
  exact tendsto_weighted_integral_of_continuous_mean_square_error
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR)
    (fun i => ⟨e i, he i⟩) hμ f L
    (tendsto_coordinate_composition_pairing_mean_square M g hg o hR q hq e he hF
      hclose hGram ψ φ hψ hφ) T
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
