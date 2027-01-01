/-
Copyright (c) 2026 CheegerColdingNaber and RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: CheegerColdingNaber and RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBallCover
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedPrecompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.UniformCoversFromEventual
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-! A proper pointed limit from eventual Ricci lower bounds at the blowup centers. -/

noncomputable section

open Bundle Manifold Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Complete manifolds of the same positive dimension with an eventual
uniform Ricci lower bound have a proper pointed GH convergent subsequence.
Moving centers and collapse are allowed. -/
theorem exists_pointed_limit_of_eventual_ricci_lower
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ᶠ i in atTop,
      RicciBoundedBelow (g i) (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (b : Y),
      TendstoPointedGromovHausdorff (fun i => M (φ i)) (fun i => o (φ i)) b := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let R := fun m : ℕ => (m : ℝ)
  let u := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hc (m n : ℕ) : ∃ K : ℕ, ∀ i, ∃ s : Finset (closedBall (o i) (R m)),
      s.card ≤ K ∧ ∀ y : closedBall (o i) (R m), ∃ x ∈ s, dist y x < u n := by
    have hR : 0 ≤ R m := Nat.cast_nonneg m
    have hu : 0 < u n := by dsimp [u]; positivity
    apply exists_uniform_closedBall_cover_bound_of_eventually M o hu
    let r := u n / 2
    let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
    let D := V (R m + r) / V (r / 3)
    have hr : 0 < r := half_pos hu
    have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos hq (by positivity))
      (hyperbolicRadialVolume_pos hq (by positivity))
    refine ⟨⌈D ^ 2⌉₊, ?_⟩
    filter_upwards [hRic] with i hi
    obtain ⟨s, hs, hc, hcard⟩ :=
      exists_finset_cover_riemannianClosedBall_of_ricci_lower (g i) (hg i) hq hR hr hi (o i)
    have hclosed : closedBall (o i) (R m) = riemannianClosedBallOf (g i) (o i) (R m) := by
      ext y
      change dist y (o i) ≤ R m ↔ edist (o i) y ≤ ENNReal.ofReal (R m)
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hR, dist_comm]
    have hs' : (s : Set (M i)) ⊆ closedBall (o i) (R m) := by rwa [hclosed]
    refine ⟨s.subtype (fun y => y ∈ closedBall (o i) (R m)), ?_, ?_⟩
    · have hcard' : (s.card : ℝ) ≤ D ^ 2 := by
        change (s.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 at hcard
        rwa [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
      calc
        _ ≤ s.card := by rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
        _ ≤ ⌈D ^ 2⌉₊ := by exact_mod_cast hcard'.trans (Nat.le_ceil _)
    · intro y
      obtain ⟨z, hz, hyz⟩ := hc y (hclosed ▸ y.property)
      refine ⟨⟨z, hs' hz⟩, Finset.mem_subtype.mpr hz, ?_⟩
      change edist (y : M i) z ≤ ENNReal.ofReal r at hyz
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hyz
      exact hyz.trans_lt (half_lt_self hu)
  choose K hK using hc
  exact exists_pointed_limit_subseq_of_closedBall_finset_covers M o R
    (fun _ => Nat.cast_nonneg _) Nat.mono_cast tendsto_natCast_atTop_atTop
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m i n => hK m n i)

end DifferentialGeometry
