/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.EuclideanIsometricProductMeasure
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicEuclideanExhaustionProduct
import CheegerColdingNaber.Geometry.RicciLimit.IsometricProductMeasure
import CheegerColdingNaber.Geometry.Metric.OriginalHarmonicProduct
import CheegerColdingNaber.Topology.MetricSpace.CoordinateProductLimitFromBallMaps

/-! Original harmonic data construct a product retaining the given exhaustion maps. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The same original exhaustion constructs the full original harmonic Euclidean
factor and identifies the SAME normalized limiting measure as its volume product. -/
theorem exists_original_harmonic_euclidean_measured_product
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu0 : ∀ i j, u i j (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z] (p : Z)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (R : ℕ → ℝ) (hR : ∀ m, 0 < R m) (hmono : Monotone R)
    (hRtop : Tendsto R atTop atTop)
    (A : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → Z)
    (hbase : ∀ m i, A m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = p)
    (δ ε : ℕ → ℕ → ℝ)
    (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (A m i x) (A m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball p (R m) → ∃ x, dist (A m i x) z ≤ δ m i)
    (hoverlap : ∀ m i x, dist (A m i x) (A (m + 1) i
      (Set.inclusion (show riemannianClosedBallOf (g i) (o i) (R m) ⊆
        riemannianClosedBallOf (g i) (o i) (R (m + 1)) from
          fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hmono (Nat.le_succ m)))) x)) ≤
      ε m i)
    (ν : Measure Z) (μ : ℕ → FiniteMeasure Z)
    (hrestrict : ∀ m, (μ m : Measure Z) = ν.restrict (ball p (R m))) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    (∀ m i, Measurable (A m i)) →
    (∀ m, Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (A m i)).toFiniteMeasure) atTop (𝓝 (μ m))) →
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
      (∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) (R m),
          dist (WithLp.toLp 2 (fun j => u (φ i) j x)) (V (A m (φ i) x)) ≤ a) ∧
      ProperSpace {z : Z // V z = 0} ∧
      ∃ F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × {z : Z // V z = 0}),
        F p = WithLp.toLp 2 (0, ⟨p, hp⟩) ∧ (∀ z, (F z).fst = V z) ∧
        (letI : MeasurableSpace {z : Z // V z = 0} := borel {z : Z // V z = 0}
         ∃ η : Measure {z : Z // V z = 0}, IsFiniteMeasureOnCompacts η ∧
           ν.map (fun z => (F z).ofLp) = volume.prod η) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hA hweak hdata
  obtain ⟨φ, hφ, V, hV, hp, hcoord, pY, F, hF0, hFcoord⟩ :=
    exists_original_harmonic_euclidean_product_on_exhaustion M g hg o hn u hu0 p
      R hR hmono hRtop A hbase δ ε hδ hε hdis hdense hoverlap hdata
  let Y := {z : Z // V z = 0}
  let : ProperSpace Y := pY
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)) :=
    borel (WithLp 2 (EuclideanSpace ℝ (Fin k) × Y))
  let : BorelSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)) := ⟨rfl⟩
  refine ⟨φ, hφ, V, hV, hp, hcoord, pY, F, hF0, hFcoord, ?_⟩
  exact normalized_riemannian_exhaustion_eq_euclidean_volume_prod_of_isometry
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
    hn (fun q hq => hφ.tendsto_atTop.eventually (hRic q hq)) R hR hRtop k F p
    (fun m i => A m (φ i)) (fun m i => hbase m (φ i)) (fun m i => δ m (φ i))
    (fun m => (hδ m).comp hφ.tendsto_atTop) (fun m i => hdis m (φ i))
    (fun m i => hdense m (φ i)) ν μ hrestrict (fun m i => hA m (φ i))
    (fun m => (hweak m).comp hφ.tendsto_atTop)
end DifferentialGeometry
