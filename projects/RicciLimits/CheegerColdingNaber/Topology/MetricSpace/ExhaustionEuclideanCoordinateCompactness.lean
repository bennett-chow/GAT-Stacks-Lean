/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionPiCoordinateCompactness
import CheegerColdingNaber.Topology.MetricSpace.PointedCoordinateLipschitz
import CheegerColdingNaber.Topology.MetricSpace.ExhaustionCoordinateConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Joint sharp Euclidean limits along every original exhaustion map. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Metric

/-- Coherent original exhaustion maps and near-unit original Euclidean
Lipschitz bounds construct one sharp joint limit. Every original map at every
fixed radius is retained, together with actual pointed coordinate convergence. -/
theorem exists_original_euclidean_coordinate_limit_on_exhaustion
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (p : Z)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hmono : Monotone R)
    (hRtop : Tendsto R atTop atTop)
    (F : ∀ m i, closedBall (o i) (R m) → Z)
    (hbase : ∀ m i, F m i ⟨o i, mem_closedBall_self (hR m)⟩ = p)
    (δ ε : ℕ → ℕ → ℝ)
    (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hε : ∀ m, Tendsto (ε m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) - dist x y| ≤ δ m i)
    (hdense : ∀ m i y, y ∈ ball p (R m) → ∃ x, dist (F m i x) y ≤ δ m i)
    (hoverlap : ∀ m i x, dist (F m i x)
      (F (m + 1) i (Set.inclusion
        (closedBall_subset_closedBall (hmono (Nat.le_succ m))) x)) ≤ ε m i)
    {ι : Type*} [Fintype ι] (u : ∀ i, X i → EuclideanSpace ℝ ι)
    (hu0 : ∀ i, u i (o i) = 0)
    (hLip : ∀ m, ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ i in atTop, LipschitzOnWith K (u i) (closedBall (o i) (R m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Z → EuclideanSpace ℝ ι,
      LipschitzWith 1 v ∧ v p = 0 ∧
      (∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
        ∀ x : closedBall (o (φ i)) (R m),
          dist (u (φ i) x) (v (F m (φ i) x)) ≤ a) ∧
      TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
        (fun i => o (φ i)) p (fun i => u (φ i)) v := by
  have hπ : LipschitzWith 1 (@WithLp.ofLp 2 (ι → ℝ)) :=
    PiLp.lipschitzWith_ofLp 2 (fun _ : ι => ℝ)
  have hsup : ∀ m, ∀ K : ℝ≥0, 1 < K → ∀ᶠ i in atTop,
      LipschitzOnWith K (fun x => (u i x).ofLp) (closedBall (o i) (R m)) := by
    intro m K hK
    filter_upwards [hLip m K hK] with i hi
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh : dist (u i x).ofLp (u i y).ofLp ≤ dist (u i x) (u i y) := by
      simpa only [NNReal.coe_one, one_mul] using hπ.dist_le_mul (u i x) (u i y)
    exact hh.trans (hi.dist_le_mul x hx y hy)
  obtain ⟨φ, hφ, w, hw, hw0, hc⟩ := exists_original_pi_coordinate_limit_on_exhaustion
    X o p R hR hmono F hbase δ ε hδ hε hdis hoverlap
    (fun i x => (u i x).ofLp) (fun i => by rw [hu0]; rfl) hsup
  let v : Z → EuclideanSpace ℝ ι := fun z => WithLp.toLp 2 (w z)
  have hvc : Continuous v := (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp hw.continuous
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L (@WithLp.toLp 2 (ι → ℝ)) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 (fun _ : ι => ℝ)⟩
  have hconv : ∀ m, ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ∀ x : closedBall (o (φ i)) (R m), dist (u (φ i) x) (v (F m (φ i) x)) ≤ a := by
    intro m a ha
    let b : ℝ := a / ((L : ℝ) + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have heq : b * ((L : ℝ) + 1) = a := by dsimp [b]; field_simp
    filter_upwards [hc m b hb] with i hi
    intro x
    have hh := (hL.dist_le_mul (u (φ i) x).ofLp (w (F m (φ i) x))).trans
      (mul_le_mul_of_nonneg_left (hi x) L.coe_nonneg)
    exact hh.trans (by nlinarith)
  have hcoord : TendstoPointedGromovHausdorffWithCoordinates (fun i => X (φ i))
      (fun i => o (φ i)) p (fun i => u (φ i)) v := by
    exact tendstoPointedGromovHausdorffWithCoordinates_of_exhaustion
      (fun i => X (φ i)) (fun i => o (φ i)) p R hR hRtop
      (fun m i => F m (φ i)) (fun m i => hbase m (φ i))
      (fun m i => δ m (φ i)) (fun m => (hδ m).comp hφ.tendsto_atTop)
      (fun m i => hdis m (φ i)) (fun m i => hdense m (φ i))
      (fun i => u (φ i)) v hconv
  refine ⟨φ, hφ, v, hcoord.lipschitzWith_one hvc ?_, ?_, hconv, hcoord⟩
  · intro r hr K hK
    obtain ⟨m, hm⟩ := (hRtop.eventually_ge_atTop r).exists
    filter_upwards [hφ.tendsto_atTop.eventually (hLip m K hK)] with i hi
    exact hi.mono (fun x hx => by
      change dist x (o (φ i)) ≤ R m
      exact (show dist x (o (φ i)) < r from hx).le.trans hm)
  · change WithLp.toLp 2 (w p) = 0
    rw [hw0]
    rfl
end Metric
