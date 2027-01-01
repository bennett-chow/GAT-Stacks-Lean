/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.CoordinateCompositionDirichletLimit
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

/-- Original B8 harmonic, Ricci and Gram hypotheses give all-index actual
Dirichlet pairings against every smooth coordinate composition for any bounded
weak scalar interior recovery. -/
theorem tendsto_original_b8_coordinate_dirichlet_pairing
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
    {Z : Type v} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i, Continuous (e i)) {F : Z → EuclideanSpace ℝ (Fin k)} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - F (e i x)‖ < ε)
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i))
    (huc : ∀ i, HasCompactSupport (u i))
    (huB : ∀ i, tsupport (u i) ⊆ riemannianBallOf (g i) (o i) 1)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ) :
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
    ∀ b : ∀ i, Lp ℝ 2 (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _),
      (∀ i, b i =ᵐ[(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _)]
        fun x : riemannianClosedBallOf (g i) (o i) 1 => u i x) →
      (∃ B : ℝ, ∀ᶠ i in atTop, ‖b i‖ ≤ B) →
      (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
        ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
        atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      Tendsto (fun i => ∫ x : riemannianClosedBallOf (g i) (o i) 1,
        (g i).inner x (Geometry.Operator.gradFun (g i) (ψ ∘ q i) x)
          (Geometry.Operator.gradFun (g i) (u i) x)
          ∂(riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one : Measure _))
        atTop (𝓝 (-∫ y, f y * (∑ α,
          fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
            (F (j y)) (EuclideanSpace.single α 1)) ∂μ)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG b hb hbNorm hbTests ψ hψ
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
  exact tendsto_coordinate_composition_dirichlet_pairing M g hg o zero_lt_one q hq2
    hLap2 e he hF hclose u hu huc huB μ j f hGram b hb hbNorm hbTests ψ hψ
end DifferentialGeometry
