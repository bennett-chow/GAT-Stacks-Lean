/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ConeBallMaps
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.RicciBallCover

/-! The normalized finite-error cone-splitting estimate on the original Ricci-bounded manifold. -/

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff ENNReal NNReal

universe u v w

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

/-- The uniform packing number supplied by the radial volume comparison on the radius-three ball. -/
def ricciUnitScaleCoverBound (n : ℕ) (κ s : ℝ) : ℕ :=
  ⌈(hyperbolicRadialVolume κ (n - 1) (3 + s / 2) /
    hyperbolicRadialVolume κ (n - 1) (s / 2 / 3)) ^ 2⌉₊

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Bishop–Gromov supplies the original-ball net assumption uniformly, even in collapse. -/
theorem hasBallNet_of_ricci_lower {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))))
    {s : ℝ} (hs : 0 < s) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    HasBallNet p 3 s (ricciUnitScaleCoverBound (Module.finrank ℝ E) κ s) := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let r := s / 2
  let V := hyperbolicRadialVolume κ (Module.finrank ℝ E - 1)
  let D := V (3 + r) / V (r / 3)
  have hr : 0 < r := half_pos hs
  have hD : 0 < D := div_pos (hyperbolicRadialVolume_pos hκ (by positivity))
    (hyperbolicRadialVolume_pos hκ (by positivity))
  obtain ⟨t, ht, hc, hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower
    g hg hκ (show (0 : ℝ) ≤ 3 by norm_num) hr hRic p
  have hclosed : closedBall p 3 = riemannianClosedBallOf g p 3 := by
    ext y
    change dist y p ≤ 3 ↔ edist p y ≤ ENNReal.ofReal 3
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3), dist_comm]
  have ht' : (t : Set M) ⊆ closedBall p 3 := hclosed ▸ ht
  refine ⟨t.subtype (fun y => y ∈ closedBall p 3), ?_, ?_⟩
  · have hh : (t.card : ℝ) ≤ D ^ 2 := by
      change (t.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 at hcard
      rwa [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hcard
    calc
      _ ≤ t.card := by rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
      _ ≤ ⌈D ^ 2⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil _)
  · intro y
    obtain ⟨z, hz, hyz⟩ := hc y (hclosed ▸ y.property)
    refine ⟨⟨z, ht' hz⟩, Finset.mem_subtype.mpr hz, ?_⟩
    change edist (y : M) z ≤ ENNReal.ofReal r at hyz
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at hyz
    exact hyz.trans_lt (half_lt_self hs)

/-- Normalized two-center cone splitting on complete connected manifolds of fixed positive
dimension. The tolerance is uniform over all basepoints, both compact links and the manifold. -/
theorem exists_ricci_coneSplitting_tolerance (k : ℕ) {κ L τ ψ : ℝ} (hκ : 0 ≤ κ)
    (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ψ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))) →
      ∀ (p q : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      dist q p ≤ 1 →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : closedBall (SplitCone.vertex : SplitCone k A) L → closedBall p L)
      (G : closedBall (EuclideanCone.vertex : EuclideanCone B) L → closedBall q L),
      IsBasedBallApproximation (by linarith : 0 ≤ L) F ε →
      IsBasedBallApproximation (by linarith : 0 ≤ L) G ε →
      (∀ a (ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k A) L),
        τ ≤ dist (F ⟨SplitCone.axis a, ha⟩).val q) → IsQuantitativelySymmetric (k + 1) ψ 1 p := by
  obtain ⟨ε, hε, hεψ, hsplit⟩ := exists_coneSplitting_ballMap_tolerance.{u,v,w} k
    (ricciUnitScaleCoverBound (Module.finrank ℝ E) κ) hL hτ hψ
  refine ⟨ε, hε, hεψ, ?_⟩
  intro M tm cm sm t2 tt sc co g hg hRic p q
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hpq
  exact hsplit M p q hpq fun s hs => hasBallNet_of_ricci_lower g hg p hκ hRic hs

end DifferentialGeometry
