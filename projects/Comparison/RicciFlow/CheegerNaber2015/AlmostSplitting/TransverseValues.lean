/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.CoordinateApproximations
import RicciFlow.CheegerNaber2015.AlmostSplitting.MetricChartFiber
import Mathlib.Topology.Connected.Clopen

/-!
# Approximation of the entire limiting transverse fiber by exact source zeros

On a connected transverse space, the set of fiber points approximable by
actual source zeros is closed. Uniform metric charts at those source zeros
make it open by the local Brouwer argument. The conclusion uses the same
based, coordinate-preserving maps throughout.
-/

noncomputable section

open Set Metric WithLp Filter
open scoped NNReal Topology

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private theorem dist_vertical {k : ℕ} {Y : Type*} [PseudoMetricSpace Y] (s t : Y) :
    dist (toLp 2 ((0 : Euc k), s)) (toLp 2 (0, t)) = dist s t := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa using prod_dist_sq_eq_of_L2 (toLp 2 ((0 : Euc k), s)) (toLp 2 (0, t))

/-- A transverse value is approximable when every sufficiently late source
contains an exact zero mapped within each prescribed target tolerance. -/
def approximableTransverseValues {k : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i) (R : ℕ → ℝ)
    (u : ∀ i, X i → Euc k) (F : ∀ i, X i → WithLp 2 (Euc k × Y)) : Set Y :=
  {s | ∀ η > 0, ∀ᶠ i in atTop, ∃ x ∈ ball (o i) (R i),
    u i x = 0 ∧ dist (F i x) (toLp 2 (0, s)) < η}

/-- Limits of transverse values approximable by exact zeros are again approximable. -/
theorem isClosed_approximableTransverseValues {k : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i) (R : ℕ → ℝ)
    (u : ∀ i, X i → Euc k) (F : ∀ i, X i → WithLp 2 (Euc k × Y)) :
    IsClosed (approximableTransverseValues o R u F) := by
  apply isClosed_of_closure_subset
  intro s hs η hη
  obtain ⟨t, ht, hst⟩ := mem_closure_iff.mp hs (η / 2) (by positivity)
  filter_upwards [ht (η / 2) (by positivity)] with i hi
  obtain ⟨x, hx, hx0, hxt⟩ := hi
  refine ⟨x, hx, hx0, ?_⟩
  have hh := dist_triangle (F i x) (toLp 2 (0, t)) (toLp 2 (0, s))
  rw [dist_vertical, dist_comm t s] at hh
  linarith

/-- For observation radii tending to infinity and errors tending to zero,
uniform charts at actual source zeros on bounded balls make the set of
approximable transverse values open. Only local continuity of the original
maps is used. -/
theorem isOpen_approximableTransverseValues_of_charts {n k : ℕ}
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Y : Type*} [PseudoMetricSpace Y] (s₀ : Y)
    (u : ∀ i, X i → Euc k) (F : ∀ i, X i → WithLp 2 (Euc k × Y))
    {R δ : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hδ : ∀ i, 0 ≤ δ i) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hF : ∀ i, IsCoordinateApproximationOnBall (o i) (toLp 2 (0, s₀))
      (u i) WithLp.fst (R i) (δ i) (F i))
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) :
    IsOpen (approximableTransverseValues o R u F) := by
  apply isOpen_iff.mpr
  intro s hs
  refine ⟨ρ / 4, by positivity, ?_⟩
  intro t ht η hη
  let D := dist s s₀
  let B := D + ρ + C * A + 5
  have hCA : 0 ≤ (C : ℝ) * A := mul_nonneg C.coe_nonneg hA.le
  let e := fun i => Real.sqrt n * (3 * C * δ i)
  let err := fun i => C * e i + 3 * δ i
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero] using hδ0.const_mul (3 * (C : ℝ)) |>.const_mul (Real.sqrt n)
  have herr0 : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero, add_zero] using (he0.const_mul (C : ℝ)).add (hδ0.const_mul 3)
  have hT : dist t s < ρ / 4 := ht
  filter_upwards [hs (min 1 (ρ / 8)) (lt_min zero_lt_one (by positivity)), hu B, hc B,
    hRtop.eventually_gt_atTop B, hδ0.eventually_lt_const (lt_min zero_lt_one
      (show (0 : ℝ) < ρ / 16 by positivity)), he0.eventually_lt_const (sub_pos.mpr haA),
    herr0.eventually_lt_const (lt_min (show (0 : ℝ) < ρ / 4 by positivity) hη)] with
      i hi hui hci hRi hδi hei herri
  obtain ⟨c, hcR, hc0, hcs⟩ := hi
  have hcs1 := lt_of_lt_of_le hcs (min_le_left ..)
  have hcsρ := lt_of_lt_of_le hcs (min_le_right ..)
  have hd1 := lt_of_lt_of_le hδi (min_le_left ..)
  have hdρ := lt_of_lt_of_le hδi (min_le_right ..)
  have hFc : dist (F i c) (toLp 2 (0, s₀)) < D + 1 := by
    have h := dist_triangle (F i c) (toLp 2 (0, s)) (toLp 2 (0, s₀))
    rw [dist_vertical] at h
    dsimp [D]; linarith
  have hco : dist c (o i) < D + 2 := by
    have h := (abs_le.mp ((hF i).distortion c hcR (o i) (mem_ball_self (hR i)))).1
    rw [(hF i).base] at h
    linarith
  have hcB : c ∈ ball (o i) B := by change dist c (o i) < B; dsimp [B]; linarith
  have hmid : ball c (C * A + 1) ⊆ ball (o i) B := by
    intro x hx
    have h := dist_triangle x c (o i)
    change dist x c < C * A + 1 at hx
    change dist x (o i) < B
    dsimp [B]; linarith
  have hden : ∀ z ∈ ball (F i c) (ρ - 2 * δ i), ∃ x ∈ ball (o i) (R i), dist (F i x) z ≤ δ i := by
    intro z hz
    apply (hF i).dense z
    have hh := dist_triangle z (F i c) (toLp 2 (0, s₀))
    change dist z (F i c) < ρ - 2 * δ i at hz
    change dist z (toLp 2 (0, s₀)) < R i - δ i
    dsimp [B] at hRi
    linarith [hδ i]
  have hnear : dist (toLp 2 (0, t)) (F i c) + ρ / 4 + 2 * δ i < ρ := by
    have h := dist_triangle (toLp 2 ((0 : Euc k), t)) (toLp 2 (0, s)) (F i c)
    rw [dist_vertical, dist_comm (toLp 2 (0, s))] at h
    linarith
  have hh := (hci c hcB hc0).exists_zero_near_transverse hA
    (show 0 < ρ / 4 by positivity) (hδ i) (F i) (u i) t (ball (o i) (R i)) hcR
    (hmid.trans (ball_subset_ball hRi.le)) (hF i).distortion hden (hui.mono hmid)
    (hF i).labels hnear (by change a + e i < A; linarith) ((herri.trans_le (min_le_left ..)).le)
  obtain ⟨x, hx, hx0, hxclose⟩ := hh
  exact ⟨x, hx, hx0, hxclose.trans_lt (herri.trans_le (min_le_right ..))⟩

/-- Every point on the limiting transverse zero fiber is approximated by
actual zeros on all sufficiently late original spaces. The ambient maps
are the very same maps realizing based, coordinate-preserving convergence. -/
theorem approximableTransverseValues_eq_univ_of_charts {n k : ℕ}
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Y : Type*} [PseudoMetricSpace Y] [PreconnectedSpace Y] (s₀ : Y)
    (u : ∀ i, X i → Euc k) (F : ∀ i, X i → WithLp 2 (Euc k × Y))
    {R δ : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hδ : ∀ i, 0 ≤ δ i) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hF : ∀ i, IsCoordinateApproximationOnBall (o i) (toLp 2 (0, s₀))
      (u i) WithLp.fst (R i) (δ i) (F i)) (hbase : ∀ i, u i (o i) = 0)
    {a A ρ : ℝ} {C : ℝ≥0} (haA : a < A) (hA : 0 < A) (hρ : 0 < ρ)
    (hu : ∀ K : ℝ, ∀ᶠ i in atTop, ContinuousOn (u i) (ball (o i) K))
    (hc : ∀ K : ℝ, ∀ᶠ i in atTop, ∀ x ∈ ball (o i) K, u i x = 0 →
      AdmitsEuclideanMetricChart n x a A ρ C) :
    approximableTransverseValues o R u F = univ := by
  apply IsClopen.eq_univ ⟨isClosed_approximableTransverseValues ..,
    isOpen_approximableTransverseValues_of_charts o s₀ u F hR hRtop hδ hδ0 hF haA hA hρ hu hc⟩
  refine ⟨s₀, fun η hη => Eventually.of_forall fun i => ⟨o i, mem_ball_self (hR i), hbase i, ?_⟩⟩
  simpa only [(hF i).base, dist_self] using hη

end Metric
