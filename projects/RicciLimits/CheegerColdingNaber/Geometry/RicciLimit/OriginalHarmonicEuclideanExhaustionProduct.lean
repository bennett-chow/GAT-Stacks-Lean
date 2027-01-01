/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicEuclideanLimitProduct
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionEuclideanCoordinateCompactness
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicLimitProduct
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

/-- Original fixed-radius harmonic Gram and Hessian errors construct the full
Euclidean coordinate and actual zero-fiber product along every specified
coherent exhaustion map. No coordinate limit or product map is an input. -/
theorem exists_original_harmonic_euclidean_product_on_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu0 : ∀ i j, u i j (o i) = 0)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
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
      ε m i) :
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
      (∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) (R m),
          dist (WithLp.toLp 2 (fun j => u (φ i) j x)) (V (A m (φ i) x)) ≤ a) ∧
      ProperSpace {z : Z // V z = 0} ∧
      ∃ F : Z ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × {z : Z // V z = 0}),
        F p = WithLp.toLp 2 (0, ⟨p, hp⟩) ∧ ∀ z, (F z).fst = V z := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hdata
  have hclosed (m i : ℕ) : riemannianClosedBallOf (g i) (o i) (R m) =
      closedBall (o i) (R m) := by
    ext x
    change edist (o i) x ≤ ENNReal.ofReal (R m) ↔ dist x (o i) ≤ R m
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (hR m).le, dist_comm]
  let lift : ∀ m i, closedBall (o i) (R m) →
      riemannianClosedBallOf (g i) (o i) (R m) :=
    fun m i x => ⟨x, (hclosed m i).symm ▸ x.property⟩
  let G : ∀ m i, closedBall (o i) (R m) → Z := fun m i x => A m i (lift m i x)
  have hGbase (m i : ℕ) : G m i ⟨o i, mem_closedBall_self (hR m).le⟩ = p :=
    hbase m i
  have hGdis (m i : ℕ) (x y : closedBall (o i) (R m)) :
      |dist (G m i x) (G m i y) - dist x y| ≤ δ m i :=
    hdis m i (lift m i x) (lift m i y)
  have hGdense (m i : ℕ) (z : Z) (hz : z ∈ ball p (R m)) :
      ∃ x, dist (G m i x) z ≤ δ m i := by
    obtain ⟨x, hx⟩ := hdense m i z hz
    exact ⟨⟨x, (hclosed m i) ▸ x.property⟩, hx⟩
  have hGov (m i : ℕ) (x : closedBall (o i) (R m)) : dist (G m i x)
      (G (m + 1) i (Set.inclusion
        (closedBall_subset_closedBall (hmono (Nat.le_succ m))) x)) ≤ ε m i :=
    hoverlap m i (lift m i x)
  have hgram := original_gram_errors_give_local_gradient_and_vector_lipschitz_bounds
    M g hg o hn u (fun r hr a ha => (hdata r hr a ha).mono fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩)
  have hzero (i : ℕ) : (WithLp.toLp 2 (fun j => u i j (o i)) :
      EuclideanSpace ℝ (Fin k)) = 0 := by
    apply (WithLp.equiv 2 _).injective
    funext j
    exact hu0 i j
  have hLip : ∀ m, ∀ K : ℝ≥0, 1 < K → ∀ᶠ i in atTop,
      LipschitzOnWith K (fun x => WithLp.toLp 2 (fun j => u i j x))
        (Metric.closedBall (o i) (R m)) :=
    fun m K hK => hgram.2 (R m) (hR m) K hK
  obtain ⟨φ, hφ, V, hV, hp, hcoord, hlim⟩ :=
    exists_original_euclidean_coordinate_limit_on_exhaustion
      M o p R (fun m => (hR m).le) hmono hRtop G hGbase δ ε hδ hε hGdis hGdense hGov
      (fun i x => WithLp.toLp 2 (fun j => u i j x)) hzero hLip
  have hprod := exists_original_harmonic_euclidean_limit_product
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i))
    hn (fun i => u (φ i)) (fun i => hu0 (φ i)) p V hV hp hlim
    (fun r hr a ha => hφ.tendsto_atTop.eventually (hdata r hr a ha))
  refine ⟨φ, hφ, V, hV, hp, ?_, hprod⟩
  intro m a ha
  filter_upwards [hcoord m a ha] with i hi
  intro x
  exact hi ⟨x, (hclosed m (φ i)) ▸ x.property⟩
end DifferentialGeometry
