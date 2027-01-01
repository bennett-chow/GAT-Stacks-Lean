/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricScalarCompactness

/-! Uniform scalar limits respect asymptotically compatible approximation maps.
Compatible continuous representatives on an open-ball exhaustion glue to an
actual global continuous function. -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- Uniform scalar limits agree wherever one approximation map is asymptotically
dense and the two maps become uniformly close. -/
theorem eqOn_of_uniform_scalar_limits_of_close_maps
    {X : ℕ → Type*} {Y : Type*} [MetricSpace Y] {U : Set Y}
    (F G : ∀ n, X n → Y) (f : ∀ n, X n → ℝ)
    (φ ψ : Y → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (δ ε : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hdense : ∀ n y, y ∈ U → ∃ x, dist (F n x) y ≤ δ n)
    (hclose : ∀ n x, dist (F n x) (G n x) ≤ ε n)
    (hlimφ : ∀ η > 0, ∀ᶠ n in atTop, ∀ x, |f n x - φ (F n x)| < η)
    (hlimψ : ∀ η > 0, ∀ᶠ n in atTop, ∀ x, |f n x - ψ (G n x)| < η) :
    EqOn φ ψ U := by
  intro y hy
  choose x hx using fun n => hdense n y hy
  have hF : Tendsto (fun n => F n (x n)) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) hx hδ)
  have hG : Tendsto (fun n => G n (x n)) atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) _ (by simpa only [zero_add] using hε.add hδ)
    intro n
    exact (dist_triangle _ (F n (x n)) _).trans
      (add_le_add (by simpa only [dist_comm] using hclose n (x n)) (hx n))
  have heφ : Tendsto (fun n => f n (x n) - φ (F n (x n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hlimφ η hη] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn (x n)
  have heψ : Tendsto (fun n => f n (x n) - ψ (G n (x n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hlimψ η hη] with n hn
    simpa only [Real.dist_eq, sub_zero] using hn (x n)
  have hd0 : Tendsto (fun n => φ (F n (x n)) - ψ (G n (x n))) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_left, sub_self] using heψ.sub heφ
  have hdlim := ((hφ.tendsto y).comp hF).sub ((hψ.tendsto y).comp hG)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdlim hd0)

/-- Compatible continuous local representatives on an increasing exhaustion
by open balls glue to one continuous function with the original representatives
on their full open balls. -/
theorem exists_continuous_gluing_on_ball_exhaustion
    {Y : Type*} [MetricSpace Y] (z : Y) (R : ℕ → ℝ) (hR : Monotone R)
    (hRtop : Tendsto R atTop atTop) (φ : ℕ → Y → ℝ)
    (hφ : ∀ m, Continuous (φ m))
    (hcompat : ∀ m, EqOn (φ m) (φ (m + 1)) (Metric.ball z (R m))) :
    ∃ u : Y → ℝ, Continuous u ∧ ∀ m, EqOn u (φ m) (Metric.ball z (R m)) := by
  classical
  have hcover (y : Y) : ∃ m, y ∈ Metric.ball z (R m) :=
    (hRtop.eventually_gt_atTop (dist y z)).exists
  have heq (m k : ℕ) (hmk : m ≤ k) : EqOn (φ m) (φ k) (Metric.ball z (R m)) := by
    induction k, hmk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hmk ih =>
      intro y hy
      exact (ih hy).trans (hcompat k (hy.trans_le (hR hmk)))
  let u (y : Y) := φ (hcover y).choose y
  have hu (m : ℕ) : EqOn u (φ m) (Metric.ball z (R m)) := by
    intro y hy
    let k := (hcover y).choose
    have hk : y ∈ Metric.ball z (R k) := (hcover y).choose_spec
    exact ((heq k (max k m) (le_max_left _ _)) hk).trans
      (((heq m (max k m) (le_max_right _ _)) hy).symm)
  refine ⟨u, continuous_iff_continuousAt.mpr ?_, hu⟩
  intro y
  obtain ⟨m, hm⟩ := hcover y
  have he : u =ᶠ[𝓝 y] φ m :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hm) (fun x hx => hu m hx)
  exact (hφ m).continuousAt.congr_of_eventuallyEq he

end RicciFlow.Analysis.Estimates
