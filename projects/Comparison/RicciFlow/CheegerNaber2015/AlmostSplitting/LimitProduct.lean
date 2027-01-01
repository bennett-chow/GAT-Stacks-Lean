/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.OriginalHarmonicEuclideanProduct
import RicciFlow.CheegerNaber2015.Laplacian.SplittingGramBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors

/-!
# The limit projection and its simultaneous zero fiber

Original harmonic tuples splitting to arbitrarily small error on each fixed
ball induce the product decomposition in Cheeger–Naber (5.7). The isometry
has that same limiting tuple as first coordinate.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal NNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Operator
  Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual maps limiting in (5.6) are the Euclidean projections in
(5.7), and the complementary proper factor is their simultaneous zero fiber. -/
theorem exists_limit_product_of_splitting_on_fixed_balls
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu0 : ∀ i a, u i a (o i) = 0) {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (hRic : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (hs : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i) (u i) (o i) R ε)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : Z → EuclideanSpace ℝ (Fin k),
      LipschitzWith 1 V ∧ ∃ hp : V p = 0,
      (letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
       letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
       TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i)) (fun i => o (φ i)) p
         (fun i x => WithLp.toLp 2 (fun j => u (φ i) j x)) V) ∧
      ProperSpace {z : Z // V z = 0} ∧
      ∃ F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × {z : Z // V z = 0}),
        F p = WithLp.toLp 2 (0, ⟨p, hp⟩) ∧ ∀ z, (F z).fst = V z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  apply exists_original_harmonic_euclidean_product_subseq M g hg o hn u hu0 p hlim
  intro R hR δ hδ
  let t := min δ (R * δ)
  have ht : 0 < t := lt_min hδ (mul_pos hR hδ)
  have htδ : t ≤ δ := min_le_left _ _
  have htRδ : t ≤ R * δ := min_le_right _ _
  filter_upwards [hs R hR t ht, hRic R hR δ hδ] with i hi hcurv
  refine ⟨hi.smooth, hi.harmonic, hcurv, fun a b => ?_, fun a => ?_⟩
  · exact (hi.integral_gram_error_sq_lt a b).2.le.trans
      (mul_le_mul_of_nonneg_right ((sq_le_sq₀ ht.le hδ.le).mpr htδ) measureReal_nonneg)
  · have hh := (hi.real_error_bounds.2 a).2
    have hsq := (sq_le_sq₀ ht.le (mul_pos hR hδ).le).mpr htRδ
    rw [mul_pow] at hsq
    exact (le_of_mul_le_mul_left (hh.trans hsq) (sq_pos_of_pos hR))

end DifferentialGeometry
