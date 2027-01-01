/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicLimitProduct
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionCoordinateCompactness
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionCoordinateConvergence
import CheegerColdingNaber.Geometry.Metric.OriginalHarmonicProduct
import CheegerColdingNaber.Topology.MetricSpace.CoordinateProductLimitFromBallMaps

/-! Original harmonic data construct a product retaining the given exhaustion maps. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original harmonic functions with vanishing analytic errors construct a
proper product while retaining every given coherent exhaustion map. No limit
coordinate, coordinate convergence, line, or product is an input. -/
theorem exists_original_harmonic_product_on_exhaustion
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) (u : ∀ i, M i → ℝ)
    (hu0 : ∀ i, u i (o i) = 0)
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → ℝ,
      LipschitzWith 1 v ∧ v p = 0 ∧
      (∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g (φ i)) (o (φ i)) (R m),
          |u (φ i) x - v (A m (φ i) x)| ≤ a) ∧
      ∃ (Y : Type) (dY : MetricSpace Y),
        letI := dY
        ∃ (_ : ProperSpace Y) (b : Y) (F : Z ≃ᵢ WithLp 2 (ℝ × Y)),
          F p = toLp 2 (0, b) ∧ ∀ z, (F z).fst = v z := by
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
  have hLip : ∀ m, ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (closedBall (o i) (R m)) := by
    intro m K hK
    have hκ : 0 < (K : ℝ) - 1 := by
      have hk : (1 : ℝ) < K := by exact_mod_cast hK
      linarith
    filter_upwards [hdata (4 * R m) (by have := hR m; positivity)
      ((K : ℝ) - 1) hκ] with i hi
    obtain ⟨hf, _, hgrad, _, _, _⟩ := hi
    have hgrad' : ∀ x ∈ riemannianBallOf (g i) (o i) (4 * R m),
        Real.sqrt ((g i).inner x (gradFun (g i) (u i) x) (gradFun (g i) (u i) x)) ≤ K := by
      intro x hx
      have hh := hgrad x hx
      linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound (g i) (hg i) (o i)
      (hR m).le (show 3 * R m < 4 * R m by linarith [hR m])
      (hf.of_le (by simp)) hgrad' ((hclosed m i).symm ▸ hx) ((hclosed m i).symm ▸ hy)
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top (g i) x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |u i y - u i x| ≤ dist x y * (K : ℝ) at hh'
    simpa only [Real.dist_eq, abs_sub_comm, mul_comm] using hh'
  obtain ⟨φ, hφ, v, hv, hv0, hcoord⟩ := exists_original_coordinate_limit_on_exhaustion
    M o p R (fun m => (hR m).le) hmono G hGbase δ ε hδ hε hGdis hGov u hu0 hLip
  have hlim : TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i))
      (fun i => o (φ i)) p (fun i => u (φ i)) v := by
    apply tendstoPointedGromovHausdorffWithCoordinates_of_exhaustion
      (fun i => M (φ i)) (fun i => o (φ i)) p R (fun m => (hR m).le) hRtop
      (fun m i => G m (φ i)) (fun m i => hGbase m (φ i)) (fun m i => δ m (φ i))
      (fun m => (hδ m).comp hφ.tendsto_atTop)
      (fun m i => hGdis m (φ i)) (fun m i => hGdense m (φ i))
      (fun i => u (φ i)) v
    intro m a ha
    filter_upwards [hcoord m a ha] with i hi
    intro x
    simpa only [Real.dist_eq] using hi x
  refine ⟨φ, hφ, v, hv, hv0, ?_, ?_⟩
  · intro m a ha
    filter_upwards [hcoord m a ha] with i hi
    intro x
    exact hi ⟨x, (hclosed m (φ i)) ▸ x.property⟩
  · apply exists_original_harmonic_limit_product (fun i => M (φ i))
      (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => o (φ i)) hn
      (fun i => u (φ i)) (fun i => hu0 (φ i)) p v hv hlim
    intro r hr κ hκ
    exact hφ.tendsto_atTop.eventually (hdata r hr κ hκ)
end DifferentialGeometry
