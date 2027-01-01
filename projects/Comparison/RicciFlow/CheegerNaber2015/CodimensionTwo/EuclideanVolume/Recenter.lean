import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith

/-! Bounded recentering of a sequence with pointed limit a normed vector space. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Translating the target absorbs arbitrary bounded motion of the basepoints. -/
theorem TendstoPointedGromovHausdorff.recenter_normedAddCommGroup
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p x : ∀ i, X i}
    {E : Type*} [NormedAddCommGroup E] (h : TendstoPointedGromovHausdorff X p (0 : E))
    {D : ℝ} (hD : ∀ᶠ i in atTop, dist (x i) (p i) ≤ D) :
    TendstoPointedGromovHausdorff X x (0 : E) := by
  intro R hR ε hε
  let d := min (ε / 4) (1 / 4)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hdε : d ≤ ε / 4 := min_le_left _ _
  have hd1 : d ≤ 1 / 4 := min_le_right _ _
  have hD₀ : 0 ≤ D := let ⟨i, hi⟩ := hD.exists; dist_nonneg.trans hi
  let T := R + D + 2
  have hT : 0 < T := by dsimp [T]; linarith
  filter_upwards [h T hT d hd, hD] with i hi hiD
  obtain ⟨f, hf, hdist, hdense⟩ := hi
  let base : ball (p i) T := ⟨p i, mem_ball_self hT⟩
  let center : ball (p i) T := ⟨x i, by change dist (x i) (p i) < R + D + 2; linarith⟩
  let inc : ball (x i) R → ball (p i) T := inclusion (fun y hy => by
    change dist y (p i) < R + D + 2
    have h₁ : dist y (x i) < R := hy
    linarith [dist_triangle y (x i) (p i)])
  have hbase : f base = 0 := hf
  have hc : dist (f center) 0 ≤ D + d := by
    have h₁ := (abs_le.mp (hdist center base)).2
    rw [hbase] at h₁
    change dist (f center) 0 - dist (x i) (p i) ≤ d at h₁
    linarith
  refine ⟨fun y => f (inc y) - f center, sub_self _, ?_, ?_⟩
  · intro a b
    rw [dist_sub_right]
    exact (hdist (inc a) (inc b)).trans (by linarith)
  · intro v hv
    have hv' : dist v 0 < R - ε := hv
    let w := v + f center
    have hw : dist w (f center) = dist v 0 := by simp [w]
    have hwT : w ∈ ball (0 : E) (T - d) := by
      change dist w 0 < (R + D + 2) - d
      linarith [dist_triangle w (f center) 0]
    obtain ⟨z, hz⟩ := hdense w hwT
    have hzR : dist (z : X i) (x i) < R := by
      have hh := (abs_le.mp (hdist z center)).1
      change -d ≤ dist (f z) (f center) - dist (z : X i) (x i) at hh
      linarith [dist_triangle (f z) w (f center)]
    refine ⟨⟨z, hzR⟩, ?_⟩
    change dist (f z - f center) v ≤ ε
    rw [dist_sub_eq_dist_add_left]
    exact hz.trans (by linarith)

end Metric
