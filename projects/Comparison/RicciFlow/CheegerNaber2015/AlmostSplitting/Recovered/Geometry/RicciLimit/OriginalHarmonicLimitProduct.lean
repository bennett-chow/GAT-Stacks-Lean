/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.OriginalHarmonicProduct
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CoordinateProductLimitFromBallMaps

/-! Original harmonic errors on every fixed ball yield the specified limit product. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original centered harmonic functions, with vanishing errors on each fixed
ball, determine the first coordinate of a global product whenever their actual
pointed coordinate convergence is given. That convergence is an explicit input;
ordinary pointed metric convergence alone does not specify a limit function. -/
theorem exists_original_harmonic_limit_product
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (u : ∀ i, M i → ℝ)
    (hu0 : ∀ i, u i (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (v : Z → ℝ) (hv : LipschitzWith 1 v)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorffWithCoordinates M o p u v) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ (R : ℝ), 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ContMDiffOn I 𝓘(ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) R) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) R,
        laplacian (LeviCivita (g i)) (g i) (u i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) R,
        Real.sqrt ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)) ≤ 1 + δ) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x) - 1) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        δ ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R) ∧
      (∫ x, normSq0S (g i) x 2 (hessTensorAt (g i) (u i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ δ ^ 2) →
    ∃ (Y : Type) (dY : MetricSpace Y),
      letI := dY
      ∃ (_ : ProperSpace Y) (b : Y) (F : Z ≃ᵢ WithLp 2 (ℝ × Y)),
        F p = toLp 2 (0, b) ∧ ∀ z, (F z).fst = v z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hdata
  apply TendstoPointedGromovHausdorffWithCoordinates.exists_real_product_of_eventual_ball_maps
    M o u v hv hlim
  intro R hR ε hε
  obtain ⟨S, hS, δ, hδ, happ⟩ := exists_original_harmonic_product_constants
    (Module.finrank ℝ E) hn hR (mul_pos hε hR)
  filter_upwards [hdata S (by linarith) δ hδ,
    hdata (108 * R) (by positivity) δ hδ] with i hi hiH
  obtain ⟨hf, hΔ, hgrad, hRic, hG, _⟩ := hi
  obtain ⟨_, _, _, _, _, hH⟩ := hiH
  obtain ⟨Y, dY, cY, y₀, F, hF0, hFd, hFden, hFc⟩ :=
    happ E rfl H I (M i) (g i) (hg i) (o i) (u i) (hu0 i) hf hΔ hgrad hRic hG hH
  let : MetricSpace Y := dY
  let : CompactSpace Y := cY
  refine ⟨Y, dY, cY, y₀, F, hF0, hFd, hFden, ?_⟩
  intro x
  simpa only [Real.dist_eq, abs_sub_comm] using hFc x
end DifferentialGeometry
