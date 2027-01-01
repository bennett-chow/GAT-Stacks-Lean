/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.ConcentricMass
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakBallInterior
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.RicciMeasuredSupport

/-! Pointed measured ball limits and full interior mass.
The sharp Bishop--Gromov profile prevents boundary concentration.
This fixed-radius result does not construct a compatible pointed exhaustion. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology
open scoped NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- Actual weak ball limits place full mass in the open reference ball. -/
theorem measure_openBall_riemannian_measured_limit_eq_one_of_eventually_local_ricci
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
    (ν : ProbabilityMeasure Z) (z : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 z) →
    (ν : Measure Z) (ball z R) = 1 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hz
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  have hed (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso (i : ℕ) : Isometry (e i) := fun x y => (he i x y).trans (hed i x y).symm
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hV : 0 < V R := hyperbolicRadialVolume_pos hq hR
  have hVc : ContinuousAt V R :=
    ((hyperbolicSn_continuous q).pow (Module.finrank ℝ E - 1)).integral_hasStrictDerivAt
      0 R |>.hasDerivAt.continuousAt
  let c := fun r => ENNReal.ofReal (V r / V R)
  apply ProbabilityMeasure.measure_ball_eq_one_of_inner_mass_profile hν hz hR c
    (ENNReal.continuous_ofReal.continuousAt.comp (hVc.div_const (V R)))
    (by dsimp [c]; rw [div_self hV.ne', ENNReal.ofReal_one])
  intro r hr hrR
  filter_upwards [hRic] with i hi
  rw [ProbabilityMeasure.map_apply' _ (heiso i).continuous.measurable.aemeasurable
    measurableSet_ball]
  let o' : riemannianClosedBallOf (g i) (o i) R := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  have hpre : e i ⁻¹' ball (e i o') r =
      (Subtype.val : riemannianClosedBallOf (g i) (o i) R → M i) ⁻¹'
        riemannianBallOf (g i) (o i) r := by
    ext x
    change dist (e i x) (e i o') < r ↔ riemannianEDistOf (g i) (o i) x < ENNReal.ofReal r
    rw [← edist_lt_ofReal, he, riemannianEDistOf_comm]
  rw [hpre]
  have hmap := congrArg
    (fun μ : Measure (M i) => μ (riemannianBallOf (g i) (o i) r))
    (map_subtype_riemannianBallProbability (g i) (hg i) (o i) R hR)
  have hball : MeasurableSet (riemannianBallOf (g i) (o i) r) :=
    (isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const).measurableSet
  rw [Measure.map_apply measurable_subtype_coe hball] at hmap
  rw [hmap]
  exact cond_riemannianBall_concentric_lower_bound_of_local_ricci
    (g i) (hg i) (o i) hq hr hrR.le hi

/-- Actual weak ball limits place full mass in the open reference ball. -/
theorem measure_openBall_riemannian_measured_limit_eq_one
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
    (ν : ProbabilityMeasure Z) (z : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 z) →
    (ν : Measure Z) (ball z R) = 1 := by
  exact measure_openBall_riemannian_measured_limit_eq_one_of_eventually_local_ricci
    M g hg o hq hR (Eventually.of_forall fun i => ricciBoundedBelowOn_of_global (hRic i))
    e he ν z

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology GromovHausdorff
open scoped NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]


/-- Construct the pointed measured ball limit with full support and full open-ball mass. -/
theorem exists_pointed_measured_riemannianBall_subseq_with_interior_mass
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
          ∃ (L : TopologicalSpace.NonemptyCompacts Z) (ν : ProbabilityMeasure Z) (z : Z),
            Tendsto (fun n => hausdorffDist (Set.range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (riemannianBallProbability (g (φ n)) (hg (φ n))
              (o (φ n)) R hR).map (e n)) atTop (𝓝 ν) ∧ (ν : Measure Z) (L : Set Z) = 1 ∧
            (ν : Measure Z).support = (L : Set Z) ∧ z ∈ (L : Set Z) ∧ (L : Set Z) ⊆ closedBall z R ∧
            Tendsto (fun n => e n ⟨o (φ n), by
              change riemannianEDistOf (g (φ n)) (o (φ n)) (o (φ n)) ≤ ENNReal.ofReal R
              rw [riemannianEDistOf_self]
              exact bot_le⟩) atTop (𝓝 z) ∧
            (ν : Measure Z) (ball z R) = 1 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  obtain ⟨σ, hσ, Z, mZ, cZ, h⟩ :=
    exists_measured_riemannianBall_subseq_with_full_support M g hg o hq hR hRic
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, hL, hν, hνL, hsupp⟩ := h
  let o' (n : ℕ) : riemannianClosedBallOf (g (σ n)) (o (σ n)) R := ⟨o (σ n), by
    change riemannianEDistOf (g (σ n)) (o (σ n)) (o (σ n)) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  obtain ⟨z, τ, hτ, hz⟩ := CompactSpace.tendsto_subseq (fun n => e n (o' n))
  have hzL : z ∈ (L : Set Z) := by
    have hzero : Tendsto (fun n => infDist (e (τ n) (o' (τ n))) (L : Set Z)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => infDist_nonneg)
        (fun n => infDist_le_hausdorffDist_of_mem (mem_range_self (o' (τ n))) ?_)
        (hL.comp hτ.tendsto_atTop)
      exact hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨e (τ n) (o' (τ n)), mem_range_self _⟩ L.nonempty
        ((isCompact_univ : IsCompact (univ : Set Z)).isBounded.subset (subset_univ _))
        L.isCompact.isBounded
    exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
      (tendsto_nhds_unique ((continuous_infDist_pt (L : Set Z)).continuousAt.tendsto.comp hz) hzero)
  have hLball : (L : Set Z) ⊆ closedBall z R := by
    intro p hp
    change dist p z ≤ R
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlateL : ∀ᶠ n in atTop, hausdorffDist (range (e (τ n))) (L : Set Z) < ε / 2 :=
      (hL.comp hτ.tendsto_atTop).eventually (Iio_mem_nhds (by positivity))
    have hlatez : ∀ᶠ n in atTop, dist (e (τ n) (o' (τ n))) z < ε / 2 :=
      (tendsto_iff_dist_tendsto_zero.mp hz).eventually (Iio_mem_nhds (by positivity))
    obtain ⟨n, hnL, hnz⟩ := (hlateL.and hlatez).exists
    have hfin : hausdorffEDist (range (e (τ n))) (L : Set Z) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        ⟨e (τ n) (o' (τ n)), mem_range_self _⟩ L.nonempty
        ((isCompact_univ : IsCompact (univ : Set Z)).isBounded.subset (subset_univ _))
        L.isCompact.isBounded
    obtain ⟨x, ⟨y, rfl⟩, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hp hnL hfin
    have hy : dist (e (τ n) y) (e (τ n) (o' (τ n))) ≤ R := by
      apply (edist_le_ofReal hR.le).mp
      rw [he, riemannianEDistOf_comm]
      exact y.property
    have htri := dist_triangle p (e (τ n) y) z
    have htri' := dist_triangle (e (τ n) y) (e (τ n) (o' (τ n))) z
    rw [dist_comm (e (τ n) y) p] at hxy
    linarith
  have hinterior := measure_openBall_riemannian_measured_limit_eq_one
    (fun n => M (σ (τ n))) (fun n => g (σ (τ n))) (fun n => hg (σ (τ n)))
    (fun n => o (σ (τ n))) hq hR (fun n => hRic (σ (τ n)))
    (fun n => e (τ n)) (fun n => he (τ n)) ν z
    (hν.comp hτ.tendsto_atTop) hz
  exact ⟨σ ∘ τ, hσ.comp hτ, Z, mZ, cZ, (fun n => e (τ n)), (fun n => he (τ n)),
    L, ν, z, hL.comp hτ.tendsto_atTop, hν.comp hτ.tendsto_atTop, hνL, hsupp, hzL, hLball, hz,
    hinterior⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
