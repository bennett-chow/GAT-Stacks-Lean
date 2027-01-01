import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.SequenceChart
import RicciFlow.CheegerNaber2015.RegularConvergence.TwoBallEmbedding

/-! Original finite-ball Euclidean epsilon regularity for the harmonic radius. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle
universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Vanishing Ricci tensor and convergence of just the original closed two-ball to its Euclidean
counterpart produce a genuine harmonic chart of radius one at the original marked point. -/
theorem eventually_hasEllipticChart_one_of_euclideanTwoBall {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hc : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : ∀ i, ProperSpace (M i) := fun i => (hc i).properSpace_toPseudoMetricSpace
    Tendsto (fun i => ghDistClosedBalls (p i) (0 : Euc n) 2) atTop (𝓝 0) →
    ∀ᶠ i in atTop, HasEllipticChart (g i) (1 / 2) 2 (p i) 1 := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hc i).properSpace_toPseudoMetricSpace
  intro hGH
  obtain ⟨δ,hδ,b,hb,_,H⟩ := exists_uniform_interior_chart_radius_of_euclidean_ball.{u} hn 1
  by_contra hno
  have hs := (not_eventually.mp hno).and_eventually
    (hRic.and ((hη.eventually_lt_const zero_lt_one).and (hGH.eventually_lt_const hδ)))
  obtain ⟨σ,hσ,hbase⟩ := extraction_of_frequently_atTop hs
  have hR (i : ℕ) := (hbase i).2.1
  have hR₁ (i : ℕ) (x : M (σ i)) : Real.sqrt
      (normSq0S (g (σ i)) x 2 (metricRicciAt (g (σ i)) x)) ≤ 1 :=
    (hR i x).trans (hbase i).2.2.1.le
  have hlow i : RicciBoundedBelow (g (σ i)) (-((n - 1 : ℕ) : ℝ)) :=
    ricciBoundedBelow_of_metricRicci_norm_le (g (σ i)) _ (fun x =>
      (hR₁ i x).trans (by exact_mod_cast (show 1 ≤ n-1 by omega)))
  have hsmall (i : ℕ) (x : M (σ i))
      (hx : (riemannianEDistOf (g (σ i)) x (p (σ i))).toReal ≤ 3 / 2) :
      HasEllipticChart (g (σ i)) (1 / 2) 2 x b :=
    H _ (g (σ i)) (hc (σ i)) (p (σ i)) (hR₁ i) (hbase i).2.2.2 x hx
  obtain ⟨τ,hτ,W,e,hsrc,ht,hmark,hmet,him,htrack⟩ := exists_euclideanTwoBall_embeddings hn
    (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hc (σ i)) (fun i => p (σ i))
    (hη.comp hσ.tendsto_atTop) (Eventually.of_forall hR) (hGH.comp hσ.tendsto_atTop)
  let idx i := σ (τ i)
  have hi : StrictMono idx := hσ.comp hτ
  have T : IsTrackedDisk (fun i => g (idx i)) (fun i => p (idx i)) e W := ⟨him,htrack⟩
  obtain ⟨i,hiGood⟩ := exists_unitChart_of_tracked_embeddings hn T (fun i => hc (idx i))
    (fun i => hlow (τ i)) (hη.comp hi.tendsto_atTop) (fun i => hR (τ i)) hb
    (fun i => hsmall (τ i))
    (fun i => ball_subset_closedBall.trans (hsrc i)) ht hmark
    tendsto_one_div_add_atTop_nhds_zero_nat hmet
  exact (hbase (τ i)).1 hiGood

end DifferentialGeometry.HarmonicRadius
