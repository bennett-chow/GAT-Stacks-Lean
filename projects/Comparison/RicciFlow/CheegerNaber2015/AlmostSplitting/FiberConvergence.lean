/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.TransverseValues

/-! # Pointed convergence of exact fibers in the ambient subspace distances -/

noncomputable section

open Set Metric WithLp Filter
open scoped Topology

namespace Metric

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {k : ℕ} {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] {u : ∀ i, X i → Euc k}
    {F : ∀ i, X i → WithLp 2 (Euc k × Y)} {R : ℕ → ℝ}

/-- Approximation by exact source zeros becomes uniform on each compact
subset of the transverse factor. The same observation maps are retained. -/
theorem eventually_uniform_fiber_approximation_of_isCompact {K : Set Y} (hK : IsCompact K)
    (h : K ⊆ approximableTransverseValues o R u F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ K, ∃ x ∈ ball (o i) (R i),
      u i x = 0 ∧ dist (F i x) (toLp 2 (0, y)) < ε := by
  obtain ⟨t, htK, ht, hcover⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 2 by positivity)
  have hall := (eventually_all_finite ht).mpr fun y hy => h (htK hy) (ε / 2) (by positivity)
  filter_upwards [hall] with i hi
  intro y hy
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp (hcover hy)
  obtain ⟨x, hx, hx0, hxs⟩ := hi s hs
  refine ⟨x, hx, hx0, ?_⟩
  have hvert : dist (toLp 2 ((0 : Euc k), s)) (toLp 2 (0, y)) = dist y s := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa [dist_comm y s] using prod_dist_sq_eq_of_L2 (toLp 2 ((0 : Euc k), s)) (toLp 2 (0, y))
  have hh := dist_triangle (F i x) (toLp 2 (0, s)) (toLp 2 (0, y))
  rw [hvert] at hh
  change dist y s < ε / 2 at hys
  linarith

/-- The exact, pointed source zero sets converge to the transverse factor
in the distances induced from their respective ambient spaces. The map
on each fiber is the second projection of the original ambient approximation. -/
theorem tendstoPointedGromovHausdorff_zeroFibers [ProperSpace Y] (s₀ : Y)
    {δ : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hbase : ∀ i, u i (o i) = 0)
    (hF : ∀ i, IsCoordinateApproximationOnBall (o i) (toLp 2 (0, s₀))
      (u i) WithLp.fst (R i) (δ i) (F i))
    (hfill : approximableTransverseValues o R u F = univ) :
    TendstoPointedGromovHausdorff (fun i => {x : X i // u i x = 0})
      (fun i => ⟨o i, hbase i⟩) s₀ := by
  intro r hr ε hε
  have hc : closedBall s₀ r ⊆ approximableTransverseValues o R u F := by
    rw [hfill]; exact subset_univ _
  filter_upwards [hRtop.eventually_gt_atTop r,
    hδ0.eventually_lt_const (show 0 < ε / 4 by positivity),
    eventually_uniform_fiber_approximation_of_isCompact (isCompact_closedBall s₀ r) hc
      (show 0 < ε / 4 by positivity)] with i hRi hδi hi
  let b : {x : X i // u i x = 0} := ⟨o i, hbase i⟩
  let f := fun x : ball b r => (F i x.val.val).snd
  have hmem (x : ball b r) : x.val.val ∈ ball (o i) (R i) :=
    (show dist x.val.val (o i) < r from x.property).trans hRi
  have hfst (x : ball b r) : dist (F i x.val.val).fst 0 ≤ δ i := by
    have h := (hF i).labels _ (hmem x)
    rwa [x.val.property, dist_comm] at h
  refine ⟨f, by change (F i (o i)).snd = s₀; rw [(hF i).base]; rfl, ?_, ?_⟩
  · intro x y
    have hd := abs_le.mp ((hF i).distortion _ (hmem x) _ (hmem y))
    have hs := dist_snd_le (F i x.val.val) (F i y.val.val)
    have hp := prod_dist_L2_le_add (F i x.val.val) (F i y.val.val)
    have hh := dist_triangle (F i x.val.val).fst 0 (F i y.val.val).fst
    rw [dist_comm 0] at hh
    change |dist (F i x.val.val).snd (F i y.val.val).snd - dist x.val.val y.val.val| ≤ ε
    rw [abs_le]
    constructor <;> linarith [hfst x, hfst y, hd.1, hd.2]
  · intro y hy
    have hy' : dist y s₀ < r - ε := hy
    obtain ⟨x, hx, hx0, hxy⟩ := hi y (show dist y s₀ ≤ r by linarith)
    have hd := (abs_le.mp ((hF i).distortion x hx (o i) (mem_ball_self (hR i)))).1
    rw [(hF i).base] at hd
    have hvert : dist (toLp 2 ((0 : Euc k), y)) (toLp 2 (0, s₀)) = dist y s₀ := by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      simpa using prod_dist_sq_eq_of_L2 (toLp 2 ((0 : Euc k), y)) (toLp 2 (0, s₀))
    have hh := dist_triangle (F i x) (toLp 2 (0, y)) (toLp 2 (0, s₀))
    rw [hvert] at hh
    refine ⟨⟨⟨x, hx0⟩, show dist x (o i) < r by linarith⟩, ?_⟩
    exact (dist_snd_le (F i x) (toLp 2 (0, y))).trans (hxy.le.trans (by linarith))

end Metric
