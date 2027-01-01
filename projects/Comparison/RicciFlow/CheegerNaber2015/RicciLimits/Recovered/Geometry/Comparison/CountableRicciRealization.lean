/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.CountableGromovRealization
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.RicciMeasuredPrecompact

/-! Simultaneous realizations of countably many actual Ricci balls.
Comparison input: Chow, GSM245/tex/chow-lecture11.tex,
Bishop-Gromov relative volume comparison theo and eq: r1r2 to be equality Bishop. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology
open Bundle Manifold
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers GromovHausdorff
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual Ricci lower bounds produce simultaneous compact realizations at every
prescribed radius. -/
theorem exists_countable_riemannianBall_realizations_subseq
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q) (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m,
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z)
        (e : ∀ n, riemannianClosedBallOf (g (φ n)) (o (φ n)) (R m) → Z),
        (∀ n x y, edist (e n x) (e n y) =
          riemannianEDistOf (g (φ n)) (x : M (φ n)) (y : M (φ n))) ∧
        ∃ L : NonemptyCompacts Z,
          Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) := by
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
  let X (m i : ℕ) : Type _ := ↥(riemannianClosedBallOf (g i) (o i) (R m))
  let : ∀ m i, CompactSpace (X m i) :=
    fun m i => isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) (R m))
  let : ∀ m i, Nonempty (X m i) := fun m i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let D (m : ℕ) (r : ℝ) := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R m + r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)
  let K (m n : ℕ) := ⌈D m (u n / 2) ^ 2⌉₊
  have he (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (m i : ℕ) : closedBall (o i) (R m) =
      riemannianClosedBallOf (g i) (o i) (R m) := by
    ext y
    change dist y (o i) ≤ R m ↔ riemannianEDistOf (g i) (o i) y ≤ ENNReal.ofReal (R m)
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff (hR m)]
  have hdiam (m i : ℕ) : diam (univ : Set (X m i)) ≤ 2 * R m := by
    have hd := (isometry_subtype_coe : Isometry ((↑) : X m i → M i)).diam_range
    rw [Subtype.range_coe] at hd
    rw [← hd, ← hclosed]
    exact diam_closedBall (hR m)
  have hcover (m i n : ℕ) : ∃ s : Finset (X m i), s.card ≤ K m n ∧
      ∀ y : X m i, ∃ x ∈ s, dist y x < u n := by
    have hu : 0 < u n := by dsimp [u]; positivity
    obtain ⟨s, hs, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower
      (g i) (hg i) hq (hR m) (half_pos hu) (hRic i) (o i)
    refine ⟨s.subtype (fun x => x ∈ riemannianClosedBallOf (g i) (o i) (R m)), ?_, ?_⟩
    · have hnat : (s.card : ℝ) ≤ D m (u n / 2) ^ 2 := by
        have hpos : 0 ≤ D m (u n / 2) := div_nonneg
          (hyperbolicRadialVolume_pos hq (by have := hR m; positivity)).le
          (hyperbolicRadialVolume_pos hq (by positivity)).le
        rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
        exact hcard
      calc
        (s.subtype (fun x => x ∈ riemannianClosedBallOf (g i) (o i) (R m))).card ≤ s.card := by
          rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
        _ ≤ K m n := by exact_mod_cast hnat.trans (Nat.le_ceil _)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hc y y.property
      refine ⟨⟨x, hs hx⟩, Finset.mem_subtype.mpr hx, ?_⟩
      change dist (y : M i) x < u n
      rw [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hu).le] at hxy
      exact hxy.trans_lt (half_lt_self hu)
  obtain ⟨φ, hφ, h⟩ := exists_countable_compact_realizations_subseq_of_finset_covers X
    tendsto_one_div_add_atTop_nhds_zero_nat hdiam hcover
  refine ⟨φ, hφ, fun m => ?_⟩
  obtain ⟨Z, mZ, cZ, e, hemb, L, hL⟩ := h m
  refine ⟨Z, mZ, cZ, e, ?_, L, hL⟩
  intro n x y
  exact (hemb n x y).trans (he (φ n) x y)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
