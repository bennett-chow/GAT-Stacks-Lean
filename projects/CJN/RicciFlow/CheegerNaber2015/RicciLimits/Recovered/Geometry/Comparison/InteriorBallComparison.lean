/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.RicciBallInterior
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Measure.BallProbabilityMap
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakBallComparison
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakMovingBalls
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.HausdorffSelection

/-!
# Interior comparison for actual measured Ricci-ball limits

The same source isometries transport conditional Riemannian volume and centers.
The strict interior margin first places whole source balls inside the conditioning
ball. Only then can Bishop--Gromov compare their full volumes. The limit retains
the exact hyperbolic model ratio, including for collapsed sequences.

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

/-- Interior closed balls of any actual weak measured Ricci-ball limit satisfy
the sharp model-volume comparison. Source centers and basepoints use the same
maps, and the eventual source index may depend on the radii and margin. -/
theorem measured_riemannian_limit_closedBall_ratio_of_eventually_local_ricci
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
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
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
        (ν : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp hx
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hVc (t : ℝ) : ContinuousAt V t :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 t |>.hasDerivAt.continuousAt
  let μs := fun i => ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i)).toFiniteMeasure
  have hbound (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < R - dist z p) :
      ∀ᶠ i in atTop, μs i (closedBall (e i (x i)) b) ≤
        Real.toNNReal (V b / V a) * μs i (closedBall (e i (x i)) a) := by
    have hnear : ∀ᶠ i in atTop, dist (e i (x i)) (e i ⟨o i, by
        change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
        rw [riemannianEDistOf_self]; exact bot_le⟩) < R - b :=
      (hx.dist hp).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hnear, hRic] with i hi hRici
    let oi : riemannianClosedBallOf (g i) (o i) R := ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩
    have hdiso : Isometry (e i) := fun x y => (he i x y).trans (hed i x y).symm
    have hdist : dist (x i : M i) (o i) < R - b := by
      change dist (e i (x i)) (e i oi) < R - b at hi
      rw [hdiso.dist_eq] at hi
      exact hi
    have hsub (t : ℝ) (ht : 0 < t) (htb : t ≤ b) :
        riemannianClosedBallOf (g i) (x i : M i) t ⊆ riemannianBallOf (g i) (o i) R := by
      intro y hy
      have hy' : dist y (x i : M i) ≤ t := by
        apply (edist_le_ofReal ht.le).mp
        rw [hed, riemannianEDistOf_comm]
        exact hy
      change riemannianEDistOf (g i) (o i) y < ENNReal.ofReal R
      rw [← hed, edist_comm, edist_lt_ofReal]
      have htri := dist_triangle y (x i : M i) (o i)
      linarith
    apply ENNReal.coe_le_coe.mp
    simp only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
      FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, μs,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    rw [map_riemannianBallProbability_closedBall_of_subset (g i) (hg i) (o i) hR
      (ha.trans_le hab) (e i) (he i) (x i) (hsub b (ha.trans_le hab) le_rfl),
      map_riemannianBallProbability_closedBall_of_subset (g i) (hg i) (o i) hR ha
        (e i) (he i) (x i) (hsub a ha hab)]
    calc
      _ ≤ (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R))⁻¹ *
          (ENNReal.ofReal (V b / V a) *
            riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (x i : M i) a)) :=
        mul_le_mul' le_rfl (riemannianBallOf_volume_le_hyperbolic_ratio
          (g i) (hg i) (x i : M i) hq ha hab (ricciBoundedBelowOn_mono (fun y hy => by
            apply hsub b (ha.trans_le hab) le_rfl
            exact (show riemannianEDistOf (g i) (x i : M i) y <
              ENNReal.ofReal b from hy).le) hRici))
      _ = _ := by ac_rfl
  have hcomp := FiniteMeasure.closedBall_ratio_of_tendsto
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp hν) hx V hr hrs
    (by linarith : s < R - dist z p) (hVc r) (hVc s)
    (hyperbolicRadialVolume_pos hq hr).ne' hbound
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, V,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
    (ENNReal.coe_le_coe.mpr hcomp)

/-- Interior closed balls of any actual weak measured Ricci-ball limit satisfy
the sharp model-volume comparison. Source centers and basepoints use the same
maps, and the eventual source index may depend on the radii and margin. -/
theorem measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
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
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
        (ν : Measure Z) (closedBall z r) := by
  exact measured_riemannian_limit_closedBall_ratio_of_eventually_local_ricci
    M g hg o hq hR (hRic.mono fun _ hi => ricciBoundedBelowOn_of_global hi)
    e he x ν p z hr hrs hmargin

/-- The all-index Ricci API, retained as a projection. -/
theorem measured_riemannian_limit_closedBall_ratio
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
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
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
        (ν : Measure Z) (closedBall z r) := by
  exact measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
    M g hg o hq hR (Eventually.of_forall hRic) e he x ν p z hr hrs hmargin

/-- Every positive-radius sphere strictly inside the reference ball is null
for the actual weak measured limit, without a target null-boundary assumption. -/
theorem measured_riemannian_limit_sphere_null
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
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
  have h := measured_riemannian_limit_closedBall_ratio M g hg o hq hR hRic e he x ν p z
    ha har.le hmargin hν hp hx
  apply ENNReal.coe_le_coe.mp
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, V,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h

/-- The actual source volumes, normalized by the reference-ball volumes,
converge for moving centers and radii strictly inside the measured limit ball. -/
theorem tendsto_riemannianBall_volume_of_measured_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (x : ∀ i, riemannianClosedBallOf (g i) (o i) R)
    (ν : ProbabilityMeasure Z) (p z : Z) {rs : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hmargin : dist z p + r < R) (hrs : Tendsto rs atTop (𝓝 r)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    Tendsto (fun i => e i (x i)) atTop (𝓝 z) →
    Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R))⁻¹ *
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (x i : M i) (rs i)))
      atTop (𝓝 ((ν : Measure Z) (ball z r))) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp hx
  have hsphere := measured_riemannian_limit_sphere_null M g hg o hq hR hRic e he x
    ν p z hr hmargin hν hp hx
  have hmass := FiniteMeasure.tendsto_closedBall_of_sphere_null
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp hν) hx hrs hsphere
  have heq : (ν : Measure Z) (closedBall z r) = (ν : Measure Z) (ball z r) := by
    rw [← closedBall_sdiff_sphere, measure_sdiff_null hsphere]
  have hmass' : Tendsto (fun i =>
      ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i) : Measure Z)
        (closedBall (e i (x i)) (rs i))) atTop (𝓝 ((ν : Measure Z) (ball z r))) := by
    have hh := ENNReal.tendsto_coe.mpr hmass
    simpa only [Function.comp_apply, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, heq] using hh
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  let oi (i : ℕ) : riemannianClosedBallOf (g i) (o i) R := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hnear : ∀ᶠ i in atTop, dist (e i (x i)) (e i (oi i)) + rs i < R :=
    ((hx.dist hp).add hrs).eventually (Iio_mem_nhds hmargin)
  apply hmass'.congr'
  filter_upwards [hnear, hrs.eventually (Ioi_mem_nhds hr)] with i hi hri
  apply map_riemannianBallProbability_closedBall_of_subset (g i) (hg i) (o i) hR hri
    (e i) (he i) (x i)
  have heiso : Isometry (e i) := fun a b => (he i a b).trans (hed i a b).symm
  rw [heiso.dist_eq] at hi
  intro y hy
  have hyd : dist y (x i : M i) ≤ rs i := by
    apply (edist_le_ofReal hri.le).mp
    rw [hed, riemannianEDistOf_comm]
    exact hy
  change riemannianEDistOf (g i) (o i) y < ENNReal.ofReal R
  rw [← hed, edist_comm, edist_lt_ofReal]
  have htri := dist_triangle y (x i : M i) (o i)
  change dist (x i : M i) (o i) + rs i < R at hi
  linarith

/-- Every point of the Hausdorff limit admits actual source centers through
the given maps. Their normalized ball volumes converge at every positive
interior radius, including along converging sequences of radii. -/
theorem exists_centers_tendsto_riemannianBall_volume
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p z : Z) (hz : z ∈ L) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∃ x : ∀ i, riemannianClosedBallOf (g i) (o i) R,
      Tendsto (fun i => e i (x i)) atTop (𝓝 z) ∧
      ∀ (rs : ℕ → ℝ) (r : ℝ), 0 < r → dist z p + r < R →
        Tendsto rs atTop (𝓝 r) →
        Tendsto (fun i =>
          (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R))⁻¹ *
            riemannianVolumeMeasure I (M i) (g i)
              (riemannianBallOf (g i) (x i : M i) (rs i)))
          atTop (𝓝 ((ν : Measure Z) (ball z r))) := by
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
  refine ⟨x, hx, ?_⟩
  intro rs r hr hm hrs
  exact tendsto_riemannianBall_volume_of_measured_limit M g hg o hq hR hRic e he x ν p z
    hr hm hrs hν hp hx

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
