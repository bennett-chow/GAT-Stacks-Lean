/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionLaplacianLimit
import CheegerColdingNaber.Geometry.RicciLimit.OriginalInteriorGramError
import CheegerColdingNaber.Geometry.RicciLimit.OriginalUnitGramErrors
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! Actual B8 Gram data produce a common vanishing interior error parameter. -/
universe v
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B8 harmonic, Ricci and squared Gram bounds imply strong mean-square
and weighted convergence of every smooth coordinate-composition Laplacian on B1. -/
theorem original_b8_coordinate_composition_laplacian_convergence
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 8))
    (hLap : ∀ i α, ∀ x ∈ riemannianBallOf (g i) (o i) 8,
      laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    {ν : ProbabilityMeasure Z} :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (fun y => q i y α) x)
        (gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map
      (show C(riemannianClosedBallOf (g i) (o i) 1, Z) from ⟨e i, he i⟩))
      atTop (𝓝 ν) →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
        (laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x -
          ∑ α, fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
            (F (e i x)) (EuclideanSpace.single α 1)) ^ 2
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
        atTop (𝓝 0)) ∧
      ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
        T (e i x) * laplacian (LeviCivita (g i)) (g i) (ψ ∘ q i) x
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
        atTop (𝓝 (∫ z, T z * (∑ α, fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
          (F z) (EuclideanSpace.single α 1)) ∂(ν : Measure Z))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hμ ψ hψ
  obtain ⟨δ, _, hδzero, hRic2, hGi2, hG2⟩ :=
    exists_original_b8_interior_gram_error_sequence M g hg o hn κ hκ hκzero hRic q hGi hG
  have hGram := tendsto_original_unit_gram_errors M g hg o δ hδzero hRic2 q hGi2 hG2
  have hq2 (i : ℕ) : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) (2 * 1)) := by
    apply (hq i).mono
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) * 1 ≤ 8))
  have hLap2 (i : ℕ) (α : Fin k) :
      ∀ x ∈ riemannianBallOf (g i) (o i) (2 * 1),
        laplacian (LeviCivita (g i)) (g i) (fun y => q i y α) x = 0 := by
    intro x hx
    exact hLap i α x (hx.trans_le
      (ENNReal.ofReal_le_ofReal (by norm_num : (2 : ℝ) * 1 ≤ 8)))
  exact ⟨tendsto_coordinate_composition_laplacian_mean_square M g hg o zero_lt_one q hq2
    hLap2 e he hF hclose hGram ψ hψ,
    tendsto_coordinate_composition_weighted_laplacian M g hg o zero_lt_one q hq2
      hLap2 e he hF hclose hGram hμ ψ hψ⟩
end DifferentialGeometry
