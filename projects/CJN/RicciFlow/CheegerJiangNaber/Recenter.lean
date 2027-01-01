/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.Geometry.Comparison.RecenteredNoncollapse
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! Recenter the actual smooth presentation at an arbitrary point of the limit.
The volume lower bound changes by an explicit positive model-volume factor;
it is not assumed uniform over all points of an unbounded limit space. -/

noncomputable section
open Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ENNReal Manifold
universe u

namespace CheegerJiangNaber

/-- Unit-ball noncollapse remaining after moving the source center by at most D. -/
def recenteredVolumeLowerBound (n : ℕ) (v D : ℝ) : ℝ :=
  v * modelVolume (-1) n 1 / modelVolume (-1) n (D + 1)

theorem recenteredVolumeLowerBound_pos {n : ℕ} (hn : 0 < n)
    {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    0 < recenteredVolumeLowerBound n v D := by
  have h₁ : 0 < modelVolume (-1) n 1 :=
    modelVolume_pos hn zero_lt_one ⟨zero_le_one, by norm_num⟩
  have hR : 0 < modelVolume (-1) n (D + 1) :=
    modelVolume_pos hn (by linarith) ⟨by linarith, by norm_num⟩
  exact div_pos (mul_pos hv h₁) hR

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- Every limit point admits a recentered presentation of the same dimension and
Ricci bound, with an explicit noncollapse loss depending on its distance to p.
The source manifolds are a subsequence of the original ones, with new basepoints. -/
theorem IsNoncollapsedRicciLimit.recenter {n : ℕ} {v : ℝ} {X : Type u}
    [MetricSpace X] {p : X} (h : IsNoncollapsedRicciLimit n v p) (hn : 0 < n) (q : X) :
    IsNoncollapsedRicciLimit n (recenteredVolumeLowerBound n v (dist q p + 2)) q := by
  obtain ⟨P⟩ := h
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, ConnectedSpace (P.manifolds i).M := fun i => (P.normalized i).1
  let : ∀ i, TopologicalSpace.MetrizableSpace (P.manifolds i).M :=
    fun i => Manifold.metrizableSpace (𝓡 n) (P.manifolds i).M
  let : ∀ i, PseudoMetricSpace (P.manifolds i).M :=
    fun i => (P.manifolds i).metric.toPseudoMetricSpace
  obtain ⟨φ, _, a, ha, hrec⟩ := P.convergence.exists_recentered_subsequence q
  let Q i := (P.manifolds (φ i)).repoint (a i)
  have hQ i : IsNormalizedNoncollapsed (Q i)
      (recenteredVolumeLowerBound n v (dist q p + 2)) := by
    dsimp only [Q, PointedRiemannianManifold.repoint, IsNormalizedNoncollapsed]
    refine ⟨(P.normalized (φ i)).1, (P.normalized (φ i)).2.1,
      (P.normalized (φ i)).2.2.1, ?_⟩
    have hRic : RicciBoundedBelow (P.manifolds (φ i)).metric
        (((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 : ℕ) : ℝ) * (-1)) := by
      simpa using (P.normalized (φ i)).2.2.1
    have hd : riemannianEDistOf (P.manifolds (φ i)).metric (a i)
        (P.manifolds (φ i)).basepoint ≤ ENNReal.ofReal (dist q p + 2) := by
      rw [← (P.manifolds (φ i)).metric.toPseudoMetricSpace_edist, edist_dist]
      exact ENNReal.ofReal_le_ofReal (ha i)
    simpa only [recenteredVolumeLowerBound, finrank_euclideanSpace_fin] using
      unitBall_volume_lower_at_bounded_center (P.manifolds (φ i)).metric
        (P.normalized (φ i)).2.1 (by norm_num : (-1 : ℝ) ≤ 0) hRic
        (P.manifolds (φ i)).basepoint (a i) (by positivity : 0 ≤ dist q p + 2)
        hd (P.normalized (φ i)).2.2.2
  exact ⟨{ manifolds := Q, normalized := hQ, convergence := hrec }⟩

end CheegerJiangNaber
