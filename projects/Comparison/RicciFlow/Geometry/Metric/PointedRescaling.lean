/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed
import RicciFlow.Geometry.Metric.PositiveRescaling
import Mathlib.Topology.MetricSpace.Isometry

/-! Exact pointed isometries and common scaling; BBI Exercise 8.2.3. -/

noncomputable section
open Set Metric
namespace Metric
open Filter
open scoped Topology

/-- Exact pointed isometries onto the target give pointed convergence. -/
theorem tendstoPointedGromovHausdorff_of_isometries
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (p : Y)
    (f : ∀ n, X n → Y) (hf : ∀ n, Isometry (f n))
    (hp : ∀ n, f n (o n) = p) (hs : ∀ n, Function.Surjective (f n)) :
    TendstoPointedGromovHausdorff X o p := by
  intro R hR ε hε
  filter_upwards [] with n
  refine ⟨fun x => f n x, hp n, ?_, ?_⟩
  · intro x y
    change |dist (f n (x : X n)) (f n (y : X n)) - dist (x : X n) y| ≤ ε
    rw [(hf n).dist_eq, sub_self, abs_zero]
    exact hε.le
  · intro y hy
    obtain ⟨x, rfl⟩ := hs n y
    have hx : x ∈ ball (o n) R := by
      have hh : dist (f n x) p < R - ε := hy
      rw [← hp n, (hf n).dist_eq] at hh
      change dist x (o n) < R
      linarith
    exact ⟨⟨x, hx⟩, by simpa using hε.le⟩

/-- A common positive scaling of source and target preserves pointed convergence. -/
theorem TendstoPointedGromovHausdorff.rescale
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [mY : PseudoMetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p) (c : ℝ) (hc : 0 < c) :
    @TendstoPointedGromovHausdorff X (fun n => (mX n).rescale c hc) o
      Y (mY.rescale c hc) p := by
  intro R hR ε hε
  filter_upwards [h (R / c) (div_pos hR hc) (ε / c) (div_pos hε hc)] with n hn
  obtain ⟨f, hbase, hdist, hdense⟩ := hn
  let inc : @ball (X n) ((mX n).rescale c hc) (o n) R → ball (o n) (R / c) :=
    fun x => ⟨x, ((mX n).rescale_ball c hc (o n) R) ▸ x.property⟩
  refine ⟨fun x => f (inc x), hbase, ?_, ?_⟩
  · intro x y
    have hh := hdist (inc x) (inc y)
    change |c * dist (f (inc x)) (f (inc y)) - c * dist (x : X n) y| ≤ ε
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    change |dist (f (inc x)) (f (inc y)) - dist (x : X n) y| ≤ ε / c at hh
    have hh' := (le_div_iff₀ hc).mp hh
    nlinarith
  · intro y hy
    have hy' : y ∈ ball p (R / c - ε / c) := by
      change c * dist y p < R - ε at hy
      change dist y p < R / c - ε / c
      rw [← sub_div, lt_div_iff₀ hc, mul_comm]
      exact hy
    obtain ⟨x, hx⟩ := hdense y hy'
    have hxR : (x : X n) ∈ @ball (X n) ((mX n).rescale c hc) (o n) R := by
      rw [(mX n).rescale_ball c hc]
      exact x.property
    refine ⟨⟨x, hxR⟩, ?_⟩
    change c * dist (f x) y ≤ ε
    have hh := (le_div_iff₀ hc).mp hx
    nlinarith
end Metric
