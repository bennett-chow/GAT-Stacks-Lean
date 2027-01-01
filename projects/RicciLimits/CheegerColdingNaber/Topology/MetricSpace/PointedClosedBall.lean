/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.Pointed
import CheegerColdingNaber.Topology.MetricSpace.RadialGeodesic

/-! Exact closed-ball approximations from pointed convergence to a geodesic target.
Only target radial geodesics are needed; source geodesics are not assumed.
Source: BBI Exercise8.1.3 and the boundary warning in Exercise8.1.4, p273. -/

noncomputable section
namespace Metric
open Set Filter
open scoped Topology

/-- Radial truncation in a geodesic target turns buffered open-ball maps into
approximations between exact closed balls. No source geodesics are required. -/
theorem exists_closedBall_approximation_of_pointed_approximation
    {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    (o : X) (p : Y) (R η : ℝ) (hR : 0 < R) (hη : 0 < η)
    (hηR : 3 * η < R) (hη1 : η < 1)
    (hseg : ∀ y : Y, ∃ γ : Path p y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist p y)
    (f : ball o (R + 1) → Y)
    (hf0 : f ⟨o, by simp only [mem_ball, dist_self]; linarith⟩ = p)
    (hfd : ∀ x y, |dist (f x) (f y) - dist x y| ≤ η)
    (hden : ∀ y, y ∈ ball p (R + 1 - η) → ∃ x, dist (f x) y ≤ η) :
    ∃ F : closedBall o R → closedBall p R,
      F ⟨o, by simp only [mem_closedBall, dist_self]; exact hR.le⟩ =
        ⟨p, by simp only [mem_closedBall, dist_self]; exact hR.le⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 3 * η) ∧
      ∀ y, ∃ x, dist (F x) y ≤ 5 * η := by
  have hproj (y : Y) : ∃ z : Y,
      dist z p = min R (dist y p) ∧ dist z y = max (dist y p - R) 0 := by
    obtain ⟨γ, hγ⟩ := hseg y
    exact exists_radial_point_of_geodesic p y γ hγ R hR.le
  choose P hPball hPdist using hproj
  have hPmem (y : Y) : P y ∈ closedBall p R := by
    change dist (P y) p ≤ R
    rw [hPball]
    exact min_le_left _ _
  have hPp : P p = p := by
    apply dist_eq_zero.mp
    rw [hPball, dist_self, min_eq_right hR.le]
  have hPnear (y : Y) (hy : dist y p ≤ R + η) : dist (P y) y ≤ η := by
    rw [hPdist, max_le_iff]
    exact ⟨by linarith, hη.le⟩
  let inc : closedBall o R → ball o (R + 1) :=
    Set.inclusion (fun _ hx => hx.trans_lt (lt_add_one R))
  let oo : ball o (R + 1) := ⟨o, by simp only [mem_ball, dist_self]; linarith⟩
  have hfball (x : closedBall o R) : dist (f (inc x)) p ≤ R + η := by
    have hh := (abs_le.mp (hfd (inc x) oo)).2
    change dist (f (inc x)) (f oo) - dist (x : X) o ≤ η at hh
    rw [show f oo = p from hf0] at hh
    have hx : dist (x : X) o ≤ R := x.property
    linarith
  let F : closedBall o R → closedBall p R := fun x => ⟨P (f (inc x)), hPmem _⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change P (f oo) = p
    rw [show f oo = p from hf0, hPp]
  · intro x y
    have hx := hPnear (f (inc x)) (hfball x)
    have hy := hPnear (f (inc y)) (hfball y)
    have hxy := abs_le.mp (hfd (inc x) (inc y))
    have h1 := dist_triangle4 (P (f (inc x))) (f (inc x)) (f (inc y)) (P (f (inc y)))
    have h2 := dist_triangle4 (f (inc x)) (P (f (inc x))) (P (f (inc y))) (f (inc y))
    rw [dist_comm (f (inc y)) (P (f (inc y)))] at h1
    rw [dist_comm (f (inc x)) (P (f (inc x)))] at h2
    change |dist (P (f (inc x))) (P (f (inc y))) - dist (x : X) (y : X)| ≤ 3 * η
    change -η ≤ dist (f (inc x)) (f (inc y)) - dist (x : X) (y : X) ∧
      dist (f (inc x)) (f (inc y)) - dist (x : X) (y : X) ≤ η at hxy
    rw [abs_le]
    constructor <;> linarith
  · intro y
    obtain ⟨γ, hγ⟩ := hseg y
    obtain ⟨z, hzp, hzy⟩ := exists_radial_point_of_geodesic p y γ hγ (R - 3 * η)
      (by linarith)
    have hzp' : dist z p ≤ R - 3 * η := hzp.trans_le (min_le_left _ _)
    have hzy' : dist z (y : Y) ≤ 3 * η := by
      rw [hzy, max_le_iff]
      have hy : dist (y : Y) p ≤ R := y.property
      exact ⟨by linarith, by positivity⟩
    have hz : z ∈ ball p (R + 1 - η) := by change dist z p < _; linarith
    obtain ⟨x, hx⟩ := hden z hz
    have hd := (abs_le.mp (hfd x oo)).1
    change -η ≤ dist (f x) (f oo) - dist (x : X) o at hd
    rw [show f oo = p from hf0] at hd
    have ht := dist_triangle (f x) z p
    have hxR : (x : X) ∈ closedBall o R := by change dist (x : X) o ≤ R; linarith
    let xR : closedBall o R := ⟨x, hxR⟩
    have hh := hPnear (f (inc xR)) (hfball xR)
    have ht' := dist_triangle4 (P (f x)) (f x) z y
    change dist (P (f x)) (f x) ≤ η at hh
    refine ⟨xR, ?_⟩
    change dist (P (f x)) (y : Y) ≤ 5 * η
    linarith

/-- A geodesic pointed target admits exact-radius closed-ball approximations
with arbitrarily small distortion and density errors. -/
theorem TendstoPointedGromovHausdorff.closedBall_approximations
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p)
    (hseg : ∀ y : Y, ∃ γ : Path p y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist p y)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ F : closedBall (o n) R → closedBall p R,
      F ⟨o n, by simp only [mem_closedBall, dist_self]; exact hR.le⟩ =
        ⟨p, by simp only [mem_closedBall, dist_self]; exact hR.le⟩ ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ ε) ∧
      ∀ y, ∃ x, dist (F x) y ≤ ε := by
  let η := min (ε / 10) (min (R / 6) (1 / 2))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hηε : η ≤ ε / 10 := min_le_left _ _
  have hηR : η ≤ R / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [h (R + 1) (by linarith) η hη] with n hn
  obtain ⟨f, hf0, hfd, hden⟩ := hn
  obtain ⟨F, hF0, hFd, hFden⟩ := exists_closedBall_approximation_of_pointed_approximation
    (o n) p R η hR hη (by linarith) (by linarith) hseg f hf0 hfd hden
  refine ⟨F, hF0, fun x y => (hFd x y).trans (by linarith), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hFden y
  exact ⟨x, hx.trans (by linarith)⟩
end Metric
