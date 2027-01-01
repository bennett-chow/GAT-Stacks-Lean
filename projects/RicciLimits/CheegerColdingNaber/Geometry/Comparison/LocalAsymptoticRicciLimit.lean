/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.InteriorBallComparison
import CheegerColdingNaber.Geometry.Comparison.AsymptoticRicciLimit
import CheegerColdingNaber.Geometry.Measure.BallProbabilityMap
import CheegerColdingNaber.MeasureTheory.WeakBallComparison
import CheegerColdingNaber.MeasureTheory.WeakMovingBalls
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection

/-!
# Sharp interior power comparison under vanishing local Ricci errors

Asymptotically nonnegative Ricci control is required only on the reference ball.
The fixed positive hyperbolic comparison parameter tends to zero after passage
to the same measured limit. A strict interior margin preserves full ball masses.
Hausdorff convergence supplies source centers for every point of the actual limit.

Sources: Cheeger--Colding I, (1.2)--(1.12), pp. 415--417; Chow, Lectures on
Differential Geometry, GSM245/tex/chow-lecture11.tex, labels
`Bishop-Gromov relative volume comparison theo` and `eq: r1r2 to be equality Bishop`.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem measured_riemannian_limit_euclidean_ratio_of_local_ricci
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (ν : ProbabilityMeasure Z) (p z : Z) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hmargin : dist z p + s < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    Tendsto (fun i => e i (x i)) atTop (𝓝 z) →
    (ν : Measure Z) (closedBall z s) ≤
      ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) *
        (ν : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp hx
  have hn : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := by
    have := NeZero.ne (Module.finrank ℝ E)
    omega
  rw [← hn]
  apply closedBall_euclidean_ratio_of_hyperbolic_comparison
    (ν : Measure Z) (Module.finrank ℝ E - 1) z hr hrs
  intro q hq
  exact measured_riemannian_limit_closedBall_ratio_of_eventually_local_ricci
    M g hg o hq.le hR (hRic q hq) e he x ν p z hr hrs hmargin hν hp hx

theorem measured_riemannian_limit_euclidean_ratio_at_limit_point
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p z : Z) (hz : z ∈ L) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hmargin : dist z p + s < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (ν : Measure Z) (closedBall z s) ≤
      ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) *
        (ν : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (i : ℕ) : Type _ := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (X i) :=
    fun i => isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  have heiso (i : ℕ) : Isometry (e i) := fun x y =>
    (he i x y).trans (IsRiemannianManifold.out (I := I) (x : M i) (y : M i)).symm
  obtain ⟨x, hx⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist X
    (fun i => ⟨e i, (heiso i).continuous⟩) hL hz
  exact measured_riemannian_limit_euclidean_ratio_of_local_ricci
    M g hg o hR hRic e he x ν p z hr hrs hmargin hν hp hx

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
