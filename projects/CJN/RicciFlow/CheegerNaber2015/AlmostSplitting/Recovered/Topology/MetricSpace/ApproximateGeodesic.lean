/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Compact limits of approximate segments and transport through buffered approximations.
Approximating maps need not be continuous; the limiting distance formula proves continuity. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace Metric

/-- Pointwise asymptotically constant-speed segments in a fixed compact ball
have an actual constant-speed geodesic limit. -/
theorem exists_geodesic_of_approximate_segments
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (a b p : Y) (R : ℝ)
    (f : ℕ → unitInterval → Y)
    (hbound : ∀ n t, f n t ∈ closedBall p R)
    (h0 : Tendsto (fun n => f n 0) atTop (𝓝 a))
    (h1 : Tendsto (fun n => f n 1) atTop (𝓝 b))
    (hdist : ∀ s t, Tendsto (fun n => dist (f n s) (f n t)) atTop
      (𝓝 (dist s t * dist a b))) :
    ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hex (t : unitInterval) : ∃ y : Y, Tendsto (fun n => f n t) (U : Filter ℕ) (𝓝 y) := by
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall p R).ultrafilter_le_nhds'
      (U.map (fun n => f n t)) (hU (Eventually.of_forall fun n => hbound n t))
    exact ⟨y, hy⟩
  choose F hF using hex
  have hF0 : F 0 = a := tendsto_nhds_unique (hF 0) (h0.mono_left hU)
  have hF1 : F 1 = b := tendsto_nhds_unique (hF 1) (h1.mono_left hU)
  have hFd (s t : unitInterval) : dist (F s) (F t) = dist s t * dist a b :=
    tendsto_nhds_unique ((hF s).dist (hF t)) ((hdist s t).mono_left hU)
  have hLip : LipschitzWith (Real.toNNReal (dist a b)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hFd, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  exact ⟨⟨⟨F, hLip.continuous⟩, hF0, hF1⟩, hFd⟩
end Metric
namespace Metric
open Set Filter
open scoped Topology

/-- A buffered pointed approximation transports a source geodesic to an approximate segment. -/
theorem exists_approximate_segment_of_pointed_approximation
    {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    (o : X) (p a b : Y) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hseg : ∀ x y : X, ∃ γ : Path x y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist x y)
    (f : ball o (4 * (dist a p + dist b p + 5)) → Y)
    (hf0 : f ⟨o, by simp only [mem_ball, dist_self]; positivity⟩ = p)
    (hfd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε)
    (hden : ∀ y, y ∈ ball p (4 * (dist a p + dist b p + 5) - ε) →
      ∃ x, dist (f x) y ≤ ε) :
    ∃ F : unitInterval → Y,
      dist (F 0) a ≤ ε ∧ dist (F 1) b ≤ ε ∧
      (∀ t, F t ∈ closedBall p (4 * (dist a p + dist b p + 5) + 1)) ∧
      ∀ s t, |dist (F s) (F t) - dist s t * dist a b| ≤ 4 * ε := by
  have ha := dist_nonneg (x := a) (y := p)
  have hb := dist_nonneg (x := b) (y := p)
  obtain ⟨x, hx⟩ := hden a (by change dist a p < _; linarith)
  obtain ⟨y, hy⟩ := hden b (by change dist b p < _; linarith)
  let oo : ball o (4 * (dist a p + dist b p + 5)) :=
    ⟨o, by simp only [mem_ball, dist_self]; positivity⟩
  have hxo : dist (x : X) o ≤ dist a p + 2 * ε := by
    have hh := (abs_le.mp (hfd x oo)).1
    change -ε ≤ dist (f x) (f oo) - dist (x : X) o at hh
    rw [show f oo = p from hf0] at hh
    have := dist_triangle (f x) a p
    linarith
  have hxy : |dist (x : X) (y : X) - dist a b| ≤ 3 * ε := by
    have hh := abs_le.mp (hfd x y)
    have h1 := dist_triangle4 (f x) a b (f y)
    have h2 := dist_triangle4 a (f x) (f y) b
    rw [dist_comm b (f y)] at h1
    rw [dist_comm a (f x)] at h2
    change -ε ≤ dist (f x) (f y) - dist (x : X) (y : X) ∧
      dist (f x) (f y) - dist (x : X) (y : X) ≤ ε at hh
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨γ, hγ⟩ := hseg x y
  have ht1 (t : unitInterval) : dist t (0 : unitInterval) ≤ 1 := by
    change |(t : ℝ) - 0| ≤ 1
    simpa only [sub_zero, abs_of_nonneg t.property.1] using t.property.2
  have hγball (t : unitInterval) : γ t ∈ ball o (4 * (dist a p + dist b p + 5)) := by
    have htx : dist (γ t) (x : X) ≤ dist (x : X) (y : X) := by
      simpa only [γ.source] using
        (hγ t 0).le.trans (mul_le_of_le_one_left dist_nonneg (ht1 t))
    have hab := dist_triangle a p b
    rw [dist_comm p b] at hab
    have hxy' := (abs_le.mp hxy).2
    have := dist_triangle (γ t) (x : X) o
    change dist (γ t) o < _
    linarith
  let F : unitInterval → Y := fun t => f ⟨γ t, hγball t⟩
  have hF0 : F 0 = f x := by simp only [F, Path.source]
  have hF1 : F 1 = f y := by simp only [F, Path.target]
  refine ⟨F, hF0 ▸ hx, hF1 ▸ hy, ?_, ?_⟩
  · intro t
    have hh := (abs_le.mp (hfd ⟨γ t, hγball t⟩ oo)).2
    change dist (F t) (f oo) - dist (γ t) o ≤ ε at hh
    rw [show f oo = p from hf0] at hh
    have ht := hγball t
    change dist (γ t) o < _ at ht
    change dist (F t) p ≤ _
    linarith
  · intro s t
    have hst1 : dist s t ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [s.property.1, s.property.2, t.property.1, t.property.2]
    have h1 := hfd ⟨γ s, hγball s⟩ ⟨γ t, hγball t⟩
    change |dist (F s) (F t) - dist (γ s) (γ t)| ≤ ε at h1
    rw [hγ] at h1
    have h2 : |dist s t * (dist (x : X) (y : X) - dist a b)| ≤ 3 * ε := by
      rw [abs_mul, abs_of_nonneg dist_nonneg]
      exact (mul_le_mul_of_nonneg_left hxy dist_nonneg).trans
        (mul_le_of_le_one_left (by positivity) hst1)
    have := abs_add_le (dist (F s) (F t) - dist s t * dist (x : X) (y : X))
      (dist s t * (dist (x : X) (y : X) - dist a b))
    have heq : dist (F s) (F t) - dist s t * dist (x : X) (y : X) +
        dist s t * (dist (x : X) (y : X) - dist a b) =
        dist (F s) (F t) - dist s t * dist a b := by ring
    rw [heq] at this
    linarith
end Metric
