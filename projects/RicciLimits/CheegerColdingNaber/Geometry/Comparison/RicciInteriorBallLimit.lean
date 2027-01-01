/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.InteriorBallComparison
import CheegerColdingNaber.Geometry.Measure.InteriorBallConditional
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.AsymptoticRicciLimit
import CheegerColdingNaber.Geometry.Measure.BallProbabilityMap
import CheegerColdingNaber.MeasureTheory.WeakBallComparison
import CheegerColdingNaber.MeasureTheory.WeakMovingBalls
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection

/-!
# The original normalized measures on inner balls

Interior spheres are null by localized radial volume comparison. Full support
and convergence of the original centers give positive inner masses. Thus
the same original embeddings give weak convergence of the actual normalized
inner-ball probabilities at arbitrary interior centers, without another subsequence.

Source: Cheeger--Colding I, (1.2)--(1.12), pp.415--417; the local comparison
proof is the Bishop--Gromov radial argument reviewed in GSM245/tex/chow-lecture11.tex.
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

theorem measured_riemannian_limit_sphere_null_of_eventually_local_ricci
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (ν : ProbabilityMeasure Z) (p z : Z) {r : ℝ}
    (hr : 0 < r) (hmargin : dist z p + r < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    Tendsto (fun i => e i (x i)) atTop (𝓝 z) →
    (ν : Measure Z) (sphere z r) = 0 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp hx
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hVc : ContinuousAt V r :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 r |>.hasDerivAt.continuousAt
  apply ν.toFiniteMeasure.sphere_null_of_ratio_bound z V hr hVc
    (hyperbolicRadialVolume_pos hq hr).ne'
  intro a ha har
  have h := measured_riemannian_limit_closedBall_ratio_of_eventually_local_ricci
    M g hg o hq hR hRic e he x ν p z
    ha har.le hmargin hν hp hx
  apply ENNReal.coe_le_coe.mp
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, V,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h

/-- The inner conditional limit is obtained from the same actual realization.
Its positive mass and null sphere follow from local Ricci comparison. -/
theorem local_ricci_interior_ball_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q a s R : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hs : 0 < s)
    (hmargin : a + s < R)
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (hxa : ∀ i, (x i : M i) ∈ riemannianClosedBallOf (g i) (o i) a)
    (hRic : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p z : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : Nonempty Z := ⟨p⟩
    let hsub (i : ℕ) := riemannianClosedBallOf_subset_of_add_radius_le (g i)
      ha hs.le hmargin.le (hxa i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R
      (by linarith)).map (e i)) atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    Tendsto (fun i => e i (x i)) atTop (𝓝 z) →
    (ν : Measure Z) (sphere z s) = 0 ∧ (ν : Measure Z) (ball z s) ≠ 0 ∧
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (x i : M i) s hs).map
      (e i ∘ Set.inclusion (hsub i))) atTop
      (𝓝 ((ν.toFiniteMeasure.restrict (ball z s)).normalize)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : Nonempty Z := ⟨p⟩
  dsimp only
  intro hν hp hx
  have hR : 0 < R := by linarith
  let oi (i : ℕ) : riemannianClosedBallOf (g i) (o i) R := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hpL : z ∈ (L : Set Z) := by
    have hzero : Tendsto (fun i => infDist (e i (x i)) (L : Set Z)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => infDist_nonneg)
        (fun i => infDist_le_hausdorffDist_of_mem (mem_range_self (x i)) ?_) hL
      exact hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨e i (x i), mem_range_self _⟩ L.nonempty
        ((isCompact_univ : IsCompact (univ : Set Z)).isBounded.subset (subset_univ _))
        L.isCompact.isBounded
    exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
      (tendsto_nhds_unique
        ((continuous_infDist_pt (L : Set Z)).continuousAt.tendsto.comp hx) hzero)
  have hsupp := support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o hq hR hRic e he L ν hL hν
  have hpos : (ν : Measure Z) (ball z s) ≠ 0 :=
    ne_of_gt ((Measure.mem_support_iff_forall (μ := (ν : Measure Z)) z).mp
      (by simpa only [hsupp] using hpL) _ (ball_mem_nhds z hs))
  have hinner : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    filter_upwards [hRic] with i hi
    exact ricciBoundedBelowOn_mono
      (riemannianBallOf_mono (g i) (o i) (by linarith : R ≤ 3 * R)) hi
  have hdist : dist z p ≤ a := by
    apply le_of_tendsto (hx.dist hp)
    apply Eventually.of_forall
    intro i
    apply (ENNReal.ofReal_le_ofReal_iff ha).mp
    rw [← edist_dist, he, riemannianEDistOf_comm]
    exact hxa i
  have hnull := measured_riemannian_limit_sphere_null_of_eventually_local_ricci
    M g hg o hq hR hinner e he x ν p z hs (by linarith) hν hp hx
  exact ⟨hnull, hpos, tendsto_interior_riemannianBallProbability
    M g hg o ha hs hmargin.le x hxa e he ν z hnull hpos hν hx⟩
/-- The inner conditional limit is obtained from the same actual realization.
Its positive mass and null sphere follow from local Ricci comparison. -/
theorem local_ricci_nested_ball_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s < R)
    (hRic : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let : Nonempty Z := ⟨p⟩
    let hsub (i : ℕ) : riemannianClosedBallOf (g i) (o i) s ⊆
        riemannianClosedBallOf (g i) (o i) R :=
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR.le)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R
      (hs.trans hsR)).map (e i)) atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (ν : Measure Z) (sphere p s) = 0 ∧ (ν : Measure Z) (ball p s) ≠ 0 ∧
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) s hs).map
      (e i ∘ Set.inclusion (hsub i))) atTop
      (𝓝 ((ν.toFiniteMeasure.restrict (ball p s)).normalize)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : Nonempty Z := ⟨p⟩
  dsimp only
  intro hν hp
  let oi (i : ℕ) : riemannianClosedBallOf (g i) (o i) R := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hzero (i : ℕ) : (oi i : M i) ∈ riemannianClosedBallOf (g i) (o i) 0 := by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 0
    rw [riemannianEDistOf_self]; exact bot_le
  exact local_ricci_interior_ball_limit M g hg o hq le_rfl hs
    (by simpa only [zero_add] using hsR) oi hzero hRic e he L hL ν p p hν hp hp

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
