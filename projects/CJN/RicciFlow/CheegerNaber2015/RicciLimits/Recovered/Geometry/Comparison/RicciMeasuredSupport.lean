/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.RicciMeasuredPrecompact
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.RelativeBallMass
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.HausdorffMeasureSupport

/-! Full support of actual normalized-volume Ricci ball limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology GromovHausdorff
open Integral.Measure
open scoped NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- Every prescribed actual measured Ricci-ball realization has full support, without
re-extraction. -/
theorem support_eq_of_riemannianBall_realization_of_eventually_local_ricci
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
    (e : ∀ n, riemannianClosedBallOf (g n) (o n) R → Z)
    (he : ∀ n x y, edist (e n x) (e n y) = riemannianEDistOf (g n) (x : M n) (y : M n))
    (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun n => hausdorffDist (Set.range (e n)) (L : Set Z)) atTop (𝓝 0) →
    Tendsto (fun n => (riemannianBallProbability (g n) (hg n) (o n) R hR).map (e n))
      atTop (𝓝 ν) → (ν : Measure Z).support = (L : Set Z) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hL hν
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (n : ℕ) : Type _ := ↥(riemannianClosedBallOf (g n) (o n) R)
  let : ∀ n, CompactSpace (X n) :=
    fun n => isCompact_iff_compactSpace.mp ((hg n).closedEBall_isCompact (o n) R)
  let : ∀ n, Nonempty (X n) := fun n => ⟨⟨o n, by
    change riemannianEDistOf (g n) (o n) (o n) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  have hdist (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hemb (n : ℕ) : Isometry (e n) := by
    intro x y
    exact (he n x y).trans (hdist n x y).symm
  apply ProbabilityMeasure.support_eq_of_isometric_realization X e hemb
    (fun n => riemannianBallProbability (g n) (hg n) (o n) R hR) hL hν
  intro r hr
  let c := ENNReal.ofReal
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (min r R / 4) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * R))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (div_pos
    (hyperbolicRadialVolume_pos hq (by exact div_pos (lt_min hr hR) (by norm_num)))
    (hyperbolicRadialVolume_pos hq (by positivity)))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hRic] with n hn
  intro x
  have hB : MeasurableSet (riemannianBallOf (g n) (x : M n) r) :=
    (isOpen_lt (continuous_riemannianEDist (g n) (x : M n))
      continuous_const).measurableSet
  have hmap := congrArg
    (fun μ : Measure (M n) => μ (riemannianBallOf (g n) (x : M n) r))
    (map_subtype_riemannianBallProbability (g n) (hg n) (o n) R hR)
  rw [Measure.map_apply measurable_subtype_coe hB] at hmap
  have hpre : (Subtype.val : X n → M n) ⁻¹'
      riemannianBallOf (g n) (x : M n) r = ball x r := by
    ext y
    change riemannianEDistOf (g n) (x : M n) (y : M n) <
      ENNReal.ofReal r ↔ dist y x < r
    rw [← hdist, edist_comm, ← edist_lt_ofReal]
    rfl
  rw [hpre] at hmap
  rw [hmap]
  exact cond_riemannianBall_ball_lower_bound_of_local_ricci (g n) (hg n) (o n)
    hq hR hr hn x.property

/-- Every prescribed actual measured Ricci-ball realization has full support, without
re-extraction. -/
theorem support_eq_of_riemannianBall_realization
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
    (e : ∀ n, riemannianClosedBallOf (g n) (o n) R → Z)
    (he : ∀ n x y, edist (e n x) (e n y) = riemannianEDistOf (g n) (x : M n) (y : M n))
    (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun n => hausdorffDist (Set.range (e n)) (L : Set Z)) atTop (𝓝 0) →
    Tendsto (fun n => (riemannianBallProbability (g n) (hg n) (o n) R hR).map (e n))
      atTop (𝓝 ν) → (ν : Measure Z).support = (L : Set Z) := by
  exact support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o hq hR (Eventually.of_forall fun i => ricciBoundedBelowOn_of_global (hRic i))
    e he L ν

/-- Actual normalized Ricci ball limits have full support on their Hausdorff limit. -/
theorem exists_measured_riemannianBall_subseq_with_full_support
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, riemannianClosedBallOf (g (φ n)) (o (φ n)) R → Z),
          (∀ n x y, edist (e n x) (e n y) =
            riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))) ∧
          ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z),
            Tendsto (fun n => hausdorffDist (Set.range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (riemannianBallProbability (g (φ n)) (hg (φ n))
              (o (φ n)) R hR).map (e n)) atTop (𝓝 ν) ∧ (ν : Measure Z) (L : Set Z) = 1 ∧
            (ν : Measure Z).support = (L : Set Z) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨φ, hφ, Z, mZ, cZ, h⟩ :=
    exists_measured_riemannianBall_subseq_of_ricci_lower M g hg o hq hR hRic
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, hL, hν, hνL⟩ := h
  refine ⟨φ, hφ, Z, mZ, cZ, e, he, L, ν, hL, hν, hνL, ?_⟩
  exact support_eq_of_riemannianBall_realization
    (fun n => M (φ n)) (fun n => g (φ n)) (fun n => hg (φ n)) (fun n => o (φ n))
    hq hR (fun n => hRic (φ n)) e he L ν hL hν
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
