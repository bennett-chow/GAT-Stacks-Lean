/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Expanding approximations determine a pointed isometry of proper spaces.
One ultrafilter and compact closed balls provide the limits and surjectivity.
The maps need not be continuous or measurable. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace Metric

/-- Expanding pointed approximations with vanishing metric and coordinate errors
determine an actual pointed isometry preserving the given continuous target coordinate.
The source coordinate need not be assumed continuous. -/
theorem exists_pointed_isometry_preserving_of_expanding_approximations
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (o : X) (p : Y) (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (f : ∀ n, ball o (R n) → Y)
    (hbase : ∀ n, f n ⟨o, by simpa using hR n⟩ = p)
    (hdist : ∀ n a b, |dist (f n a) (f n b) - dist a b| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball p (R n - δ n) → ∃ a, dist (f n a) y ≤ δ n) :
    ∀ {C : Type*} [MetricSpace C] (u : X → C) (v : Y → C), Continuous v →
      ∀ (α : ℕ → ℝ), Tendsto α atTop (𝓝 0) →
      (∀ n x, dist (v (f n x)) (u x) ≤ α n) →
      ∃ F : X ≃ᵢ Y, F o = p ∧ ∀ x, v (F x) = u x := by
  intro C _ u v hv α hα hcoord
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let g : ℕ → X → Y := fun n x => if hx : x ∈ ball o (R n) then f n ⟨x, hx⟩ else p
  have hg (n : ℕ) (x : X) (hx : x ∈ ball o (R n)) : g n x = f n ⟨x, hx⟩ := by
    simp only [g, dite_eq_left hx]
  have hgbase (n : ℕ) : g n o = p := by
    rw [hg n o (by simpa using hR n)]
    exact hbase n
  have hball (x : X) : ∀ᶠ n in atTop, x ∈ ball o (R n) :=
    hRtop.eventually_gt_atTop (dist x o)
  have hd (x y : X) : ∀ᶠ n in atTop,
      |dist (g n x) (g n y) - dist x y| ≤ δ n := by
    filter_upwards [hball x, hball y] with n hx hy
    rw [hg n x hx, hg n y hy]
    exact hdist n ⟨x, hx⟩ ⟨y, hy⟩
  have hb (x : X) : ∀ᶠ n in atTop, g n x ∈ closedBall p (dist x o + 1) := by
    filter_upwards [hd x o, hδ.eventually_lt_const zero_lt_one] with n hn hδn
    rw [hgbase n] at hn
    have hh := (abs_le.mp hn).2
    change dist (g n x) p ≤ dist x o + 1
    linarith
  have hex (x : X) : ∃ y : Y, Tendsto (fun n => g n x) (U : Filter ℕ) (𝓝 y) := by
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall p (dist x o + 1)).ultrafilter_le_nhds'
      (U.map (fun n => g n x)) (hU (hb x))
    exact ⟨y, hy⟩
  choose F hF using hex
  have hFp : F o = p := by
    apply tendsto_nhds_unique (hF o)
    simpa only [hgbase] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => p) U (𝓝 p))
  have hFi : Isometry F := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    have hlim : Tendsto (fun n => dist (g n x) (g n y)) (U : Filter ℕ) (𝓝 (dist x y)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (by
          have hh : ∀ᶠ n in (U : Filter ℕ),
              |dist (g n x) (g n y) - dist x y| ≤ δ n := hU (hd x y)
          filter_upwards [hh] with n hn
          exact hn) (hδ.mono_left hU)
    exact tendsto_nhds_unique ((hF x).dist (hF y)) hlim
  have honto : Function.Surjective F := by
    intro y
    have hey : ∀ᶠ n in atTop, ∃ a : X,
        dist a o ≤ dist y p + 2 ∧ dist (g n a) y ≤ δ n := by
      filter_upwards [hRtop.eventually_gt_atTop (dist y p + 1),
        hδ.eventually_lt_const zero_lt_one] with n hRn hδn
      have hy : y ∈ ball p (R n - δ n) := by change dist y p < R n - δ n; linarith
      obtain ⟨a, ha⟩ := hdense n y hy
      have hh := (abs_le.mp (hdist n a ⟨o, by simpa using hR n⟩)).1
      rw [hbase n] at hh
      have ht := dist_triangle (f n a) y p
      refine ⟨a, ?_, ?_⟩
      · change -δ n ≤ dist (f n a) p - dist (a : X) o at hh
        linarith
      · rw [hg n a a.property]
        exact ha
    let a : ℕ → X := fun n => if hn : ∃ a : X,
        dist a o ≤ dist y p + 2 ∧ dist (g n a) y ≤ δ n then hn.choose else o
    have ha : ∀ᶠ n in atTop,
        dist (a n) o ≤ dist y p + 2 ∧ dist (g n (a n)) y ≤ δ n := by
      filter_upwards [hey] with n hn
      simpa only [a, dite_eq_left hn] using hn.choose_spec
    obtain ⟨x, _, hx⟩ := (isCompact_closedBall o (dist y p + 2)).ultrafilter_le_nhds'
      (U.map a) (hU (ha.mono fun _ hn => hn.1))
    have hax : Tendsto a (U : Filter ℕ) (𝓝 x) := hx
    have hdistvar : ∀ᶠ n in atTop,
        dist (g n (a n)) (g n x) ≤ dist (a n) x + δ n := by
      filter_upwards [ha, hball x, hRtop.eventually_gt_atTop (dist y p + 2)] with n hn hx hRn
      have han : a n ∈ ball o (R n) := hn.1.trans_lt hRn
      rw [hg n (a n) han, hg n x hx]
      have hh := (abs_le.mp (hdist n ⟨a n, han⟩ ⟨x, hx⟩)).2
      change dist (f n ⟨a n, han⟩) (f n ⟨x, hx⟩) - dist (a n) x ≤ δ n at hh
      linarith
    have hclose : Tendsto (fun n => dist (g n (a n)) (g n x)) (U : Filter ℕ) (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hU hdistvar)
      simpa using (hax.dist (tendsto_const_nhds (x := x))).add (hδ.mono_left hU)
    have hgy : Tendsto (fun n => g n (a n)) (U : Filter ℕ) (𝓝 y) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (hU (ha.mono fun _ hn => hn.2)) (hδ.mono_left hU)
    have hgF : Tendsto (fun n => g n (a n)) (U : Filter ℕ) (𝓝 (F x)) :=
      (hF x).congr_dist (by simpa only [dist_comm] using hclose)
    exact ⟨x, tendsto_nhds_unique hgF hgy⟩
  have hpreserve (x : X) : v (F x) = u x := by
    have hclose : Tendsto (fun n => v (g n x)) (U : Filter ℕ) (𝓝 (u x)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (hα.mono_left hU)
      apply hU
      filter_upwards [hball x] with n hn
      rw [hg n x hn]
      exact hcoord n ⟨x, hn⟩
    exact tendsto_nhds_unique ((hv.tendsto (F x)).comp (hF x)) hclose
  exact ⟨⟨Equiv.ofBijective F ⟨hFi.injective, honto⟩, hFi⟩, hFp, hpreserve⟩

/-- Expanding pointed approximations with vanishing error determine a pointed
isometry between proper metric spaces. -/
theorem exists_pointed_isometry_of_expanding_approximations
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (o : X) (p : Y) (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (f : ∀ n, ball o (R n) → Y)
    (hbase : ∀ n, f n ⟨o, by simpa using hR n⟩ = p)
    (hdist : ∀ n a b, |dist (f n a) (f n b) - dist a b| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball p (R n - δ n) → ∃ a, dist (f n a) y ≤ δ n) :
    ∃ F : X ≃ᵢ Y, F o = p := by
  obtain ⟨F, hF0, _⟩ := exists_pointed_isometry_preserving_of_expanding_approximations
    o p R δ hR hRtop hδ f hbase hdist hdense (fun _ : X => (0 : ℝ))
    (fun _ : Y => (0 : ℝ)) continuous_const (fun _ => 0) tendsto_const_nhds
    (by intro n x; simp)
  exact ⟨F, hF0⟩

end Metric
