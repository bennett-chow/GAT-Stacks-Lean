/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionLaplacianMeanSquare
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import CheegerColdingNaber.MeasureTheory.MeanSquareWeakTests
import CheegerColdingNaber.Geometry.Measure.BallGreenLipschitzTest
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit
import CheegerColdingNaber.MeasureTheory.FiniteMeanSquareSum
import CheegerColdingNaber.Topology.UniformSpace.VaryingProperComposition

/-! Weak Dirichlet pairings against compact intrinsic Lipschitz source sequences. -/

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


/-- Smooth coordinate Laplacians test any weakly convergent bounded L2 interior
Lipschitz source sequence, giving original-index Dirichlet pairings with the smooth core. -/
theorem tendsto_coordinate_composition_lipschitz_dirichlet_pairing
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R) {k : ℕ}
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * R)))
    (hLap : ∀ i α, ∀ x ∈ riemannianBallOf (g i) (o i) (2 * R),
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i)
        (fun y => q i y α) x = 0)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) R, ‖q i x - F (e i x)‖ < ε)
    (u : ∀ i, M i → ℝ)
    (L₀ : ℕ → ℝ≥0)
    (hu : ∀ i x y, edist (u i x) (u i y) ≤
      (L₀ i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
    (huc : ∀ i, HasCompactSupport (u i))
    (huB : ∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) R)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ α β, Tendsto (fun i => (∫ x in riemannianBallOf (g i) (o i) R,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R))
      atTop (𝓝 0)) →
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _),
      (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)]
        fun x : riemannianClosedBallOf (g i) (o i) R => u i x) →
      (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
      (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
        ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) R,
        (g i).inner x (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
          (Geometry.Operator.gradFun (g i) (u i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _))
        atTop (𝓝 (-∫ y, f y * (∑ α,
          fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
            (F (j y)) (EuclideanSpace.single α 1)) ∂μ)) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGram b hb hbNorm hbTests ψ hψ
  obtain ⟨B, hB⟩ := hbNorm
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
  let a (i : ℕ) : C(K i, ℝ) := ⟨fun x =>
    Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i) (ψ ∘ q i) x,
    ((Geometry.Operator.contMDiffOn_laplacian_leviCivita (g i) (hU i)
      (hψq i)).continuousOn.mono (hKU i)).domRestrict⟩
  let L : C(Z, ℝ) := ⟨fun z => ∑ α,
    fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
      (F z) (EuclideanSpace.single α 1),
    continuous_finsetSum _ fun α _ =>
      ((((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
        (by simp)).clm_apply continuous_const).comp hF⟩
  have hproduct := tendsto_integral_mul_of_mean_square_and_scalar_tests
    (fun i => riemannianBallProbability (g i) (hg i) (o i) R hR)
    (fun i => ⟨e i, he i⟩) a L
    (tendsto_coordinate_composition_laplacian_mean_square M g hg o hR q hq hLap e he hF
      hclose hGram ψ hψ) b μ j f hB hbTests
  apply hproduct.neg.congr'
  apply Eventually.of_forall
  intro i
  have hsub : riemannianBallOf (g i) (o i) R ⊆ riemannianBallOf (g i) (o i) (2 * R) := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R ≤ 2 * R))
  have hgreen := integral_ballProbability_inner_gradFun_eq_neg_lipschitz_test_laplacian
    (g i) (hg i) (o i) hR ((hψq i).mono hsub) (hu i) (huc i) (huB i)
  have hright : (∫ x, b i x * a i x
      ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _)) =
      ∫ x : riemannianClosedBallOf (g i) (o i) R,
        u i x * Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i))
          (g i) (ψ ∘ q i) x
          ∂(riemannianBallProbability (g i) (hg i) (o i) R hR : Measure _) := by
    apply integral_congr_ae
    filter_upwards [hb i] with x hx
    rw [hx]
    rfl
  exact (congrArg Neg.neg hright).trans hgreen.symm
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
