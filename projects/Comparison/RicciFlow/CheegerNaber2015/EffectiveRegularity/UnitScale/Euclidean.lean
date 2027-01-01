/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.EmbeddedRecovery.EuclideanBall

/-! # The unit harmonic-radius criterion on a Euclidean two-ball -/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers Tensor0SBundle
  HarmonicRadius

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A uniform small Ricci norm and one sufficiently Euclidean unmarked closed two-ball
give an actual unit harmonic coordinate chart, with explicit two-sided ellipticity. -/
theorem exists_unit_elliptic_chart_of_euclidean_twoBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      ghDistClosedBalls p (0 : Euc n) 2 < ε → HasEllipticChart g (1 / 2) 2 p 1 := by
  classical
  by_contra! hfail
  let t (i : ℕ) := 1 / ((i : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  choose M top ch sm sep sepT sig conn g hg p hRic hB hbad using fun i => hfail (t i) (htpos i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (Euc n) (M i) := ch
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  have hlim : Tendsto (fun i => ghDistClosedBalls (p i) (0 : Euc n) 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hB i).le) ht
  have H := eventually_hasEllipticChart_one_of_euclideanTwoBall hn M g hg p ht
    (Eventually.of_forall hRic) hlim
  obtain ⟨i, hi⟩ := H.exists
  exact hbad i hi

end DifferentialGeometry
