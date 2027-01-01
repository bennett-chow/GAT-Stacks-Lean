/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbabilityMap
import CheegerColdingNaber.Geometry.Comparison.RelativeBallComparison
import CheegerColdingNaber.Geometry.Comparison.HyperbolicDimension
import Mathlib.MeasureTheory.Measure.Doubling
import CheegerColdingNaber.Geometry.Comparison.AsymptoticRicciLimit
import CheegerColdingNaber.MeasureTheory.WeakBallComparison
import CheegerColdingNaber.MeasureTheory.WeakMovingBalls
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection

/-!
# Intrinsic doubling of actual measured Ricci-ball limits

Ricci control on the source ball of radius three times the reference radius
gives uniform comparison of intersections with the original conditioning ball.
The same Hausdorff and measured realization passes this estimate to boundary
centers as well as interior centers. Pullback to the actual limit support gives
uniform local doubling; ambient doubling is neither assumed nor concluded.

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

theorem measured_riemannianBall_limit_closedBall_doubling
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (z : Z) (hz : z ∈ L) {r : ℝ}
    (hr : 0 < r) (hrR : r < R / 6) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    (ν : Measure Z) (closedBall z (2 * r)) ≤
      ENNReal.ofReal (Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
        48 ^ Module.finrank ℝ E) *
        (ν : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν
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
  let d := Module.finrank ℝ E - 1
  let C := Real.exp (q * (d : ℝ) * R) * 48 ^ Module.finrank ℝ E
  have hn : d + 1 = Module.finrank ℝ E := by
    have := NeZero.ne (Module.finrank ℝ E)
    dsimp only [d]
    omega
  have hratio : hyperbolicRadialVolume q d (2 * (3 * r)) /
      hyperbolicRadialVolume q d ((r / 2) / 4) ≤ C := by
    have h := hyperbolicRadialVolume_ratio_le_power d hq
      (by positivity : 0 < (r / 2) / 4) (by linarith : (r / 2) / 4 ≤ 2 * (3 * r))
    have heq : (2 * (3 * r)) / ((r / 2) / 4) = 48 := by
      field_simp
      ring
    rw [heq, hn] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith : 2 * (3 * r) ≤ R)
      (mul_nonneg hq (Nat.cast_nonneg d))
  let μs := fun i => ((riemannianBallProbability (g i) (hg i) (o i) R hR).map
    (e i)).toFiniteMeasure
  have hbound : ∀ᶠ i in atTop, μs i (closedBall (e i (x i)) (3 * r)) ≤
      C.toNNReal * μs i (closedBall (e i (x i)) (r / 2)) := by
    filter_upwards [hRic] with i hi
    apply ENNReal.coe_le_coe.mp
    simp only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
      FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, μs,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    rw [map_riemannianBallProbability_closedBall_inter (g i) (hg i) (o i) hR
      (by positivity : 0 < 3 * r) (e i) (he i) (x i),
      map_riemannianBallProbability_closedBall_inter (g i) (hg i) (o i) hR
        (by positivity : 0 < r / 2) (e i) (he i) (x i)]
    have hvol := riemannianBall_inter_volume_le_hyperbolic_ratio
      (g i) (hg i) (o i) hq hR (by positivity : 0 < r / 2)
      (by linarith : r / 2 ≤ 3 * r) (by linarith : 3 * r ≤ R) hi (x i).property
    have hvol' := hvol.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl)
    calc
      _ ≤ (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) R))⁻¹ *
          (ENNReal.ofReal C * riemannianVolumeMeasure I (M i) (g i)
            (riemannianBallOf (g i) (o i) R ∩ riemannianBallOf (g i) (x i : M i) (r / 2))) :=
        mul_le_mul' le_rfl hvol'
      _ = _ := by ac_rfl
  have hcomp := FiniteMeasure.closedBall_growth_of_tendsto
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν |>.comp hν) hx
    (by linarith : r / 2 < r) (by linarith : 2 * r < 3 * r) C.toNNReal hbound
  simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal, C, d,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
    (ENNReal.coe_le_coe.mpr hcomp)

/-- The intrinsic measure on the actual compact limit is uniformly locally doubling. -/
theorem isUnifLocDoublingMeasure_of_local_riemannianBall_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    IsUnifLocDoublingMeasure ((ν : Measure Z).comap (Subtype.val : L → Z)) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  have hmap : μ.map Subtype.val = (ν : Measure Z) := by
    calc
      _ = (ν : Measure Z).restrict (L : Set Z) :=
        map_comap_subtype_coe (s := (L : Set Z)) L.isCompact.measurableSet (ν : Measure Z)
      _ = (ν : Measure Z) := by
        apply Measure.restrict_eq_self_of_ae_mem
        rw [ae_iff]
        change (ν : Measure Z) (L : Set Z)ᶜ = 0
        rw [measure_compl L.isCompact.measurableSet (measure_ne_top _ _),
          measure_univ, hνL, tsub_self]
  have hball (z : L) (r : ℝ) : μ (closedBall z r) = (ν : Measure Z) (closedBall (z : Z) r) := by
    have h := congrArg (fun ρ : Measure Z => ρ (closedBall (z : Z) r)) hmap
    rw [Measure.map_apply measurable_subtype_coe measurableSet_closedBall] at h
    exact h
  let C := Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
    48 ^ Module.finrank ℝ E
  refine ⟨⟨C.toNNReal, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R / 6)] with r hr z
  change μ (closedBall z (2 * r)) ≤ (C.toNNReal : ℝ≥0∞) * μ (closedBall z r)
  rw [hball, hball, ENNReal.ofNNReal_toNNReal]
  exact measured_riemannianBall_limit_closedBall_doubling
    M g hg o hq hR hRic e he L hL ν z z.property hr.1 hr.2 hν

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
