/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBallCover
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.MeasuredGromovPrecompact

/-! Actual normalized-volume compact-ball limits under a Ricci lower bound. -/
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

/-- Actual normalized volumes of fixed positive-radius balls under a common
Ricci lower bound admit a measured compact realization through the same maps. -/
theorem exists_measured_riemannianBall_subseq_of_ricci_lower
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
              (o (φ n)) R hR).map (e n)) atTop (𝓝 ν) ∧ (ν : Measure Z) (L : Set Z) = 1 := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let : ∀ i, ProperSpace (M i) :=
    fun i => HopfRinow.properSpace_riemMetric_of_complete_metric (g i) (hg i)
  let X (i : ℕ) : Type _ := ↥(riemannianClosedBallOf (g i) (o i) R)
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, CompactSpace (X i) :=
    fun i => isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let D (r : ℝ) := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)
  let K (n : ℕ) := ⌈D (u n / 2) ^ 2⌉₊
  have he (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (i : ℕ) : closedBall (o i) R = riemannianClosedBallOf (g i) (o i) R := by
    ext y
    change dist y (o i) ≤ R ↔ riemannianEDistOf (g i) (o i) y ≤ ENNReal.ofReal R
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff hR.le]
  have hdiam (i : ℕ) : diam (univ : Set (X i)) ≤ 2 * R := by
    have hd := (isometry_subtype_coe : Isometry ((↑) : X i → M i)).diam_range
    rw [Subtype.range_coe] at hd
    rw [← hd, ← hclosed]
    exact diam_closedBall hR.le
  have hcover (i n : ℕ) : ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n := by
    have hu : 0 < u n := by dsimp [u]; positivity
    obtain ⟨s, hs, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower
      (g i) (hg i) hq hR.le (half_pos hu) (hRic i) (o i)
    refine ⟨s.subtype (fun x => x ∈ riemannianClosedBallOf (g i) (o i) R), ?_, ?_⟩
    · have hnat : (s.card : ℝ) ≤ D (u n / 2) ^ 2 := by
        have hpos : 0 ≤ D (u n / 2) := div_nonneg
          (hyperbolicRadialVolume_pos hq (by positivity)).le
          (hyperbolicRadialVolume_pos hq (by positivity)).le
        rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
        exact hcard
      calc
        (s.subtype (fun x => x ∈ riemannianClosedBallOf (g i) (o i) R)).card ≤ s.card := by
          rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
        _ ≤ K n := by exact_mod_cast hnat.trans (Nat.le_ceil _)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hc y y.property
      refine ⟨⟨x, hs hx⟩, Finset.mem_subtype.mpr hx, ?_⟩
      change dist (y : M i) x < u n
      rw [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hu).le] at hxy
      exact hxy.trans_lt (half_lt_self hu)
  obtain ⟨φ, hφ, Z, mZ, cZ, h⟩ :=
    exists_probability_compact_realization_subseq_of_finset_covers X
      (fun n => riemannianBallProbability (g n) (hg n) (o n) R hR)
      tendsto_one_div_add_atTop_nhds_zero_nat hdiam hcover
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, hemb, L, ν, hL, hν, hνL⟩ := h
  refine ⟨φ, hφ, Z, mZ, cZ, e, ?_, L, ν, hL, hν, hνL⟩
  intro n x y
  exact (hemb n x y).trans (he (φ n) x y)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
