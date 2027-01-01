/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.RadialGeodesic
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-! Exact closed-ball approximation using radial geodesics only in the source. -/
noncomputable section
namespace Metric
open Set GromovHausdorff

/-- A buffered approximation can be restricted to exact closed balls by
trimming in the source. The target need not admit radial geodesics. The resulting map remains
within twice the original distortion of the original buffered map at every source point. -/
theorem exists_closedBall_approximation_near_of_source_radial_geodesics
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (o : X) (p : Y) {R S ε δ : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (hεR : ε ≤ R)
    (hseg : ∀ x : X, ∃ γ : Path o x,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist o x)
    (f : closedBall o S → Y)
    (hf0 : f ⟨o, mem_closedBall_self (hR.trans hRS)⟩ = p)
    (hfd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε)
    (hden : ∀ y ∈ closedBall p R, ∃ x, dist (f x) y ≤ δ) :
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR⟩ = ⟨p, mem_closedBall_self hR⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * ε) ∧
      (∀ y, ∃ x, dist (F x) y ≤ 2 * δ + 3 * ε) ∧
      ∀ x : closedBall o R,
        dist (F x : Y) (f ⟨x, (closedBall_subset_closedBall hRS) x.property⟩) ≤ 2 * ε := by
  classical
  let oo : closedBall o S := ⟨o, mem_closedBall_self (hR.trans hRS)⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hfd oo oo)
  have hδ : 0 ≤ δ := by
    obtain ⟨x, hx⟩ := hden p (mem_closedBall_self hR)
    exact dist_nonneg.trans hx
  have htrim (x : X) : ∃ z : X,
      dist z o = min (R - ε) (dist x o) ∧ dist z x = max (dist x o - (R - ε)) 0 := by
    obtain ⟨γ, hγ⟩ := hseg x
    exact exists_radial_point_of_geodesic o x γ hγ (R - ε) (sub_nonneg.mpr hεR)
  choose P hPc hPd using htrim
  have hPbound (x : X) : dist (P x) o ≤ R - ε := (hPc x).trans_le (min_le_left _ _)
  have hPfix (x : X) (hx : dist x o ≤ R - ε) : P x = x := by
    apply dist_eq_zero.mp
    rw [hPd, max_eq_right (sub_nonpos.mpr hx)]
  have hPo : P o = o := hPfix o (by simpa only [dist_self] using sub_nonneg.mpr hεR)
  have hPnear (x : closedBall o R) : dist (P x) (x : X) ≤ ε := by
    rw [hPd, max_le_iff]
    exact ⟨by have hx : dist (x : X) o ≤ R := x.property; linarith, hε⟩
  let T (x : X) : closedBall o S := ⟨P x, (hPbound x).trans (by linarith)⟩
  have hfball (x : X) : f (T x) ∈ closedBall p R := by
    have hh := (abs_le.mp (hfd (T x) oo)).2
    change dist (f (T x)) (f oo) - dist (P x) o ≤ ε at hh
    rw [show f oo = p from hf0] at hh
    change dist (f (T x)) p ≤ R
    have hx := hPbound x
    linarith
  let F : closedBall o R → closedBall p R := fun x => ⟨f (T x), hfball x⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change f (T o) = p
    have hT : T o = oo := Subtype.ext hPo
    rw [hT]
    exact hf0
  · intro x y
    have hx := hPnear x
    have hy := hPnear y
    have hh := abs_le.mp (hfd (T x) (T y))
    change -ε ≤ dist (f (T x)) (f (T y)) - dist (P x) (P y) ∧
      dist (f (T x)) (f (T y)) - dist (P x) (P y) ≤ ε at hh
    have h₁ := dist_triangle4 (P x) (x : X) (y : X) (P y)
    have h₂ := dist_triangle4 (x : X) (P x) (P y) (y : X)
    rw [dist_comm (y : X) (P y)] at h₁
    rw [dist_comm (x : X) (P x)] at h₂
    change |dist (f (T x)) (f (T y)) - dist (x : X) (y : X)| ≤ 3 * ε
    rw [abs_le]
    constructor <;> linarith
  · intro y
    obtain ⟨z, hz⟩ := hden y y.property
    have hh := (abs_le.mp (hfd z oo)).1
    change -ε ≤ dist (f z) (f oo) - dist (z : X) o at hh
    rw [show f oo = p from hf0] at hh
    have ht := dist_triangle (f z) (y : Y) p
    have hy : dist (y : Y) p ≤ R := y.property
    have hzrad : dist (z : X) o ≤ R + δ + ε := by linarith
    have hnear : dist (P z) (z : X) ≤ δ + 2 * ε := by
      rw [hPd, max_le_iff]
      exact ⟨by linarith, by positivity⟩
    let x : closedBall o R := ⟨P z, (hPbound z).trans (by linarith)⟩
    have hTx : T (x : X) = T (z : X) := Subtype.ext (hPfix (P z) (hPbound z))
    have hclose := (abs_le.mp (hfd (T z) z)).2
    change dist (f (T z)) (f z) - dist (P z) (z : X) ≤ ε at hclose
    have htriangle := dist_triangle (f (T z)) (f z) (y : Y)
    refine ⟨x, ?_⟩
    change dist (f (T (x : X))) (y : Y) ≤ 2 * δ + 3 * ε
    rw [hTx]
    linarith
  · intro x
    have hh := (abs_le.mp (hfd (T x)
      ⟨x, (closedBall_subset_closedBall hRS) x.property⟩)).2
    change dist (F x : Y) (f ⟨x, (closedBall_subset_closedBall hRS) x.property⟩) -
      dist (P x) (x : X) ≤ ε at hh
    linarith [hPnear x]

/-- A buffered approximation can be restricted to exact closed balls by
trimming in the source. The target need not admit radial geodesics. -/
theorem exists_closedBall_approximation_of_source_radial_geodesics
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (o : X) (p : Y) {R S ε δ : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (hεR : ε ≤ R)
    (hseg : ∀ x : X, ∃ γ : Path o x,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist o x)
    (f : closedBall o S → Y)
    (hf0 : f ⟨o, mem_closedBall_self (hR.trans hRS)⟩ = p)
    (hfd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε)
    (hden : ∀ y ∈ closedBall p R, ∃ x, dist (f x) y ≤ δ) :
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, mem_closedBall_self hR⟩ = ⟨p, mem_closedBall_self hR⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * ε) ∧
      ∀ y, ∃ x, dist (F x) y ≤ 2 * δ + 3 * ε := by
  obtain ⟨F, hF0, hFd, hFden, _⟩ :=
    exists_closedBall_approximation_near_of_source_radial_geodesics
      o p hR hRS hεR hseg f hf0 hfd hden
  exact ⟨F, hF0, hFd, hFden⟩

/-- Source radial geodesics and a buffered approximation bound the canonical
Gromov--Hausdorff distance between actual compact closed balls. -/
theorem ghDist_closedBall_le_of_source_radial_geodesics
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (o : X) (p : Y) {R S ε δ : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (hεR : ε ≤ R)
    (hseg : ∀ x : X, ∃ γ : Path o x,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist o x)
    (f : closedBall o S → Y)
    (hf0 : f ⟨o, mem_closedBall_self (hR.trans hRS)⟩ = p)
    (hfd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ ε)
    (hden : ∀ y ∈ closedBall p R, ∃ x, dist (f x) y ≤ δ) :
    let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
    let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
    ghDist (closedBall o R) (closedBall p R) ≤ 2 * δ + 9 * ε / 2 := by
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self hR⟩⟩
  obtain ⟨F, _, hFd, hFden⟩ := exists_closedBall_approximation_of_source_radial_geodesics
    o p hR hRS hεR hseg f hf0 hfd hden
  have hh : ghDist (closedBall o R) (closedBall p R) ≤
      0 + (3 * ε) / 2 + (2 * δ + 3 * ε) := by
    apply ghDist_le_of_approx_subsets (s := univ) (fun x => F x.val)
    · intro x
      exact ⟨x, mem_univ _, by simp⟩
    · intro y
      obtain ⟨x, hx⟩ := hFden y
      exact ⟨⟨x, mem_univ _⟩, by simpa only [dist_comm] using hx⟩
    · intro x y
      change |dist x.val y.val - dist (F x.val) (F y.val)| ≤ 3 * ε
      rw [abs_sub_comm]
      exact hFd x.val y.val
  linarith
end Metric
