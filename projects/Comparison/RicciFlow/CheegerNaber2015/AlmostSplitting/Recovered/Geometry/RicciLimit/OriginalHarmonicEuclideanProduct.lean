/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.OriginalHarmonicEuclideanLimitProduct
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedEuclideanCoordinateCompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.OriginalHarmonicLimitProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The original harmonic coordinate family induces its full Euclidean zero-fiber product. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original fixed-radius harmonic Gram and Hessian errors construct the entire
joint coordinate limit from ordinary pointed convergence, and identify that
original map with the full Euclidean factor and its actual simultaneous zero fiber. -/
theorem exists_original_harmonic_euclidean_product_subseq
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu0 : ∀ i j, u i j (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∀ j, ContMDiffOn I 𝓘(ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) R)) ∧
      (∀ j x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (u i j) x = 0) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) ∧
      (∀ j l, (∫ x in riemannianBallOf (g i) (o i) R,
        ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
          if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
        δ ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) R)) ∧
      ∀ j, (∫ x, normSq0S (g i) x 2 (hessTensorAt (g i) (u i j) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R]) ≤ δ ^ 2) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Z → EuclideanSpace ℝ (Fin k),
      LipschitzWith 1 V ∧ ∃ hp : V p = 0,
      (letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
       letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
       TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i))
         (fun i => o (φ i)) p (fun i x => WithLp.toLp 2 (fun j => u (φ i) j x)) V) ∧
      ProperSpace {z : Z // V z = 0} ∧
      ∃ F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × {z : Z // V z = 0}),
        F p = WithLp.toLp 2 (0, ⟨p, hp⟩) ∧ ∀ z, (F z).fst = V z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hdata
  have hgram := original_gram_errors_give_local_gradient_and_vector_lipschitz_bounds
    M g hg o hn u (fun R hR δ hδ => (hdata R hR δ hδ).mono fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩)
  have hzero (i : ℕ) : (WithLp.toLp 2 (fun j => u i j (o i)) :
      EuclideanSpace ℝ (Fin k)) = 0 := by
    apply (WithLp.equiv 2 _).injective
    funext j
    exact hu0 i j
  have hLip : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K → ∀ᶠ i in atTop,
      LipschitzOnWith K (fun x => WithLp.toLp 2 (fun j => u i j x))
        (Metric.ball (o i) R) := by
    intro R hR K hK
    exact (hgram.2 R hR K hK).mono fun _ hi => hi.mono Metric.ball_subset_closedBall
  obtain ⟨φ, hφ, V, hV, hp, hcoord⟩ :=
    TendstoPointedGromovHausdorff.exists_euclidean_coordinate_subseq M o p hlim
      (fun i x => WithLp.toLp 2 (fun j => u i j x)) hzero hLip
  have hprod := exists_original_harmonic_euclidean_limit_product
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
    hn (fun i => u (φ i)) (fun i => hu0 (φ i)) p V hV hp hcoord
    (fun R hR δ hδ => hφ.tendsto_atTop.eventually (hdata R hR δ hδ))
  exact ⟨φ, hφ, V, hV, hp, hcoord, hprod⟩
end DifferentialGeometry
