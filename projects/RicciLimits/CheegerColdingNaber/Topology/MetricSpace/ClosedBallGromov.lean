/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointedClosedBall
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-! Exact closed balls converge in the canonical Mathlib Gromov--Hausdorff distance.
Source: BBI Exercise8.1.3; proper source and target metrics are explicit. -/

noncomputable section
namespace Metric
open Set Filter GromovHausdorff
open scoped Topology

/-- For a proper geodesic target, pointed convergence gives convergence of every
positive-radius closed ball in Mathlib's canonical Gromov--Hausdorff distance. -/
theorem TendstoPointedGromovHausdorff.tendsto_ghDist_closedBall
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, ProperSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p)
    (hseg : ∀ y : Y, ∃ γ : Path p y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist p y)
    (R : ℝ) (hR : 0 < R) :
    let : ∀ n, Nonempty (closedBall (o n) R) := fun n =>
      ⟨⟨o n, by simp only [mem_closedBall, dist_self]; exact hR.le⟩⟩
    let : Nonempty (closedBall p R) :=
      ⟨⟨p, by simp only [mem_closedBall, dist_self]; exact hR.le⟩⟩
    Tendsto (fun n => ghDist (closedBall (o n) R) (closedBall p R)) atTop (𝓝 0) := by
  let : ∀ n, Nonempty (closedBall (o n) R) := fun n =>
    ⟨⟨o n, by simp only [mem_closedBall, dist_self]; exact hR.le⟩⟩
  let : Nonempty (closedBall p R) :=
    ⟨⟨p, by simp only [mem_closedBall, dist_self]; exact hR.le⟩⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le
      (show 0 ≤ ghDist (closedBall (o n) R) (closedBall p R) from dist_nonneg)
  · intro ε hε
    filter_upwards [h.closedBall_approximations hseg R (ε / 2) hR (by positivity)] with n hn
    obtain ⟨F, _, hFd, hFden⟩ := hn
    have hh : ghDist (closedBall (o n) R) (closedBall p R) ≤ 0 + (ε / 2) / 2 + ε / 2 := by
      apply ghDist_le_of_approx_subsets (s := univ) (fun x => F x.val)
      · intro x
        exact ⟨x, mem_univ _, by simp⟩
      · intro y
        obtain ⟨x, hx⟩ := hFden y
        exact ⟨⟨x, mem_univ _⟩, by simpa only [dist_comm] using hx⟩
      · intro x y
        change |dist x.val y.val - dist (F x.val) (F y.val)| ≤ ε / 2
        rw [abs_sub_comm]
        exact hFd x.val y.val
    linarith
end Metric
