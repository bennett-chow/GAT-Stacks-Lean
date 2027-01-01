/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateConvergence

/-! Actual source Lipschitz estimates pass through coordinate convergence. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Metric

/-- A continuous coordinate limit inherits a common eventual Lipschitz bound
on each source ball. Actual density and coordinate estimates provide the two
source preimages; no Lipschitz bound on the target coordinate is assumed. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.lipschitzWith
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C]
    {p : Y} {u : ∀ n, X n → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (hv : Continuous v) {K : ℝ≥0}
    (hLip : ∀ R : ℝ, 0 < R →
      ∀ᶠ n in atTop, LipschitzOnWith K (u n) (ball (o n) R)) :
    LipschitzWith K v := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_forall_pos_le_add
  intro a ha
  obtain ⟨δx, hδx, hxcont⟩ := Metric.continuousAt_iff.mp
    (hv.continuousAt : ContinuousAt v x) (a / 4) (by positivity)
  obtain ⟨δy, hδy, hycont⟩ := Metric.continuousAt_iff.mp
    (hv.continuousAt : ContinuousAt v y) (a / 4) (by positivity)
  have hden : 0 < 2 * (3 * (K : ℝ) + 2) := by positivity
  obtain ⟨η, hη, hsmall⟩ := exists_between
    (show (0 : ℝ) < min 1 (min δx (min δy (a / (2 * (3 * (K : ℝ) + 2))))) by
      positivity)
  have hη1 : η < 1 := hsmall.trans_le (min_le_left _ _)
  have hηx : η < δx := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηy : η < δy := hsmall.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηa : η * (2 * (3 * (K : ℝ) + 2)) < a := (lt_div_iff₀ hden).mp
    (hsmall.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let R : ℝ := dist x p + dist y p + 2
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨n, hn, hln⟩ := ((h R hR η hη).and (hLip R hR)).exists
  obtain ⟨F, _, hdist, hdense, hcoord⟩ := hn
  have hxR : x ∈ ball p (R - η) := by
    change dist x p < R - η
    dsimp [R]
    linarith [dist_nonneg (x := y) (y := p)]
  have hyR : y ∈ ball p (R - η) := by
    change dist y p < R - η
    dsimp [R]
    linarith [dist_nonneg (x := x) (y := p)]
  obtain ⟨s, hs⟩ := hdense x hxR
  obtain ⟨t, ht⟩ := hdense y hyR
  have hcx := hxcont (hs.trans_lt hηx)
  have hcy := hycont (ht.trans_lt hηy)
  have hcs := hcoord s
  have hct := hcoord t
  have hst := (abs_le.mp (hdist s t)).1
  change -η ≤ dist (F s) (F t) - dist (s : X n) (t : X n) at hst
  have htri := dist_triangle4 (F s) x y (F t)
  rw [dist_comm y (F t)] at htri
  have hsource : dist (s : X n) (t : X n) ≤ dist x y + 3 * η := by linarith
  have hl := hln.dist_le_mul s s.property t t.property
  have hlbound := mul_le_mul_of_nonneg_left hsource K.coe_nonneg
  have hfirst := dist_triangle4 (v x) (v (F s)) (u n s) (u n t)
  have hlast := dist_triangle (u n t) (v (F t)) (v y)
  have hall := dist_triangle (v x) (u n t) (v y)
  rw [dist_comm (v x) (v (F s)), dist_comm (v (F s)) (u n s)] at hfirst
  nlinarith only [hηa, hcx, hcy, hcs, hct, hl, hlbound, hfirst, hlast, hall]

/-- Eventual near-unit source bounds yield the sharp unit bound for the
actual continuous limiting coordinate, with an arbitrary metric codomain. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.lipschitzWith_one
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C]
    {p : Y} {u : ∀ n, X n → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (hv : Continuous v)
    (hLip : ∀ R : ℝ, 0 < R → ∀ K : ℝ≥0, 1 < K →
      ∀ᶠ n in atTop, LipschitzOnWith K (u n) (ball (o n) R)) :
    LipschitzWith 1 v := by
  let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  let K : ℕ → ℝ≥0 := fun i => ⟨1 + δ i, by have := hδ i; positivity⟩
  have hK (i : ℕ) : 1 < K i := by change (1 : ℝ) < 1 + δ i; linarith [hδ i]
  have hvl (i : ℕ) : LipschitzWith (K i) v :=
    h.lipschitzWith hv (fun R hR => hLip R hR (K i) (hK i))
  have hlim : Tendsto (fun i => (K i : ℝ)) atTop (𝓝 1) := by
    change Tendsto (fun i : ℕ => 1 + 1 / ((i : ℝ) + 1)) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := ge_of_tendsto (hlim.mul_const (dist x y))
    (Eventually.of_forall fun i => (hvl i).dist_le_mul x y)
  simpa only [NNReal.coe_one, one_mul] using hh
end Metric
