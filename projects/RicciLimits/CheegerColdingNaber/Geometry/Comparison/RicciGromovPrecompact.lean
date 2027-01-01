/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.RicciBallCover
import CheegerColdingNaber.Topology.MetricSpace.GromovPrecompact
import Mathlib.Analysis.SpecificLimits.Basic

/-! Gromov--Hausdorff compactness of actual Ricci-lower-bounded balls. -/
noncomputable section
open Bundle Manifold Set Metric Filter Topology GromovHausdorff
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The canonical GH class of a closed ball with its actual complete
Riemannian distance. The radius may be zero. -/
def riemannianClosedBallGHSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (R : ℝ) (hR : 0 ≤ R) : GHSpace := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := HopfRinow.properSpace_riemMetric_of_complete_metric g hg
  let : CompactSpace (closedBall o R) := isCompact_iff_compactSpace.mp (isCompact_closedBall o R)
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
  exact toGHSpace (closedBall o R)

/-- Fixed-radius balls in complete connected manifolds with a common dimension
and Ricci lower bound have a GH-convergent subsequence, including collapse. -/
theorem exists_tendsto_subseq_riemannianClosedBallGHSpace
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ p : GHSpace, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => riemannianClosedBallGHSpace (g (φ n)) (hg (φ n))
        (o (φ n)) R hR) atTop (𝓝 p) := by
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
  let X (i : ℕ) : Type _ := ↥(closedBall (o i) R)
  let : ∀ i, CompactSpace (X i) :=
    fun i => isCompact_iff_compactSpace.mp (isCompact_closedBall (o i) R)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, mem_closedBall_self hR⟩⟩
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let D (r : ℝ) := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (R + r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (r / 3)
  let K (n : ℕ) := ⌈D (u n / 2) ^ 2⌉₊
  have he (i : ℕ) (x y : M i) : edist x y = riemannianEDistOf (g i) x y :=
    IsRiemannianManifold.out (I := I) x y
  have hclosed (i : ℕ) : closedBall (o i) R = riemannianClosedBallOf (g i) (o i) R := by
    ext y
    change dist y (o i) ≤ R ↔ riemannianEDistOf (g i) (o i) y ≤ ENNReal.ofReal R
    rw [← he, edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff hR]
  have hdiam (i : ℕ) : diam (univ : Set (X i)) ≤ 2 * R := by
    have hd := (isometry_subtype_coe : Isometry ((↑) : X i → M i)).diam_range
    rw [Subtype.range_coe] at hd
    rw [← hd]
    exact diam_closedBall hR
  have hcover (i n : ℕ) : ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n := by
    have hu : 0 < u n := by dsimp [u]; positivity
    obtain ⟨s, hs, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower
      (g i) (hg i) hq hR (half_pos hu) (hRic i) (o i)
    have hs' : (s : Set (M i)) ⊆ closedBall (o i) R := by rwa [hclosed]
    refine ⟨s.subtype (fun x => x ∈ closedBall (o i) R), ?_, ?_⟩
    · have hnat : (s.card : ℝ) ≤ D (u n / 2) ^ 2 := by
        have hpos : 0 ≤ D (u n / 2) := div_nonneg
          (hyperbolicRadialVolume_pos hq (by positivity)).le
          (hyperbolicRadialVolume_pos hq (by positivity)).le
        rw [← ENNReal.ofReal_pow hpos, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
        exact hcard
      calc
        (s.subtype (fun x => x ∈ closedBall (o i) R)).card ≤ s.card := by
          rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
        _ ≤ K n := by exact_mod_cast hnat.trans (Nat.le_ceil _)
    · intro y
      obtain ⟨x, hx, hxy⟩ := hc y (by rw [← hclosed]; exact y.property)
      refine ⟨⟨x, hs' hx⟩, Finset.mem_subtype.mpr hx, ?_⟩
      change dist (y : M i) x < u n
      rw [← he, edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hu).le] at hxy
      exact hxy.trans_lt (half_lt_self hu)
  obtain ⟨p, φ, hφ, hp⟩ := exists_tendsto_subseq_toGHSpace_of_finset_covers X
    tendsto_one_div_add_atTop_nhds_zero_nat hdiam hcover
  exact ⟨p, φ, hφ, hp⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
