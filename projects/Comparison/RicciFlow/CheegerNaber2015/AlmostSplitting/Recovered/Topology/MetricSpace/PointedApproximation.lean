/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-! Buffered composition and transfer through expanding pointed approximations. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Metric

/-- Compose two pointed approximations using a radius buffer in both domains. -/
theorem exists_pointed_approximation_comp_preserving
    {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (o : X) (p : Y) (q : Z) (R η : ℝ) (hR : 0 < R) (hη : 0 < η) (hηR : η < R)
    (f : ball o (2 * R) → Y) (g : ball p (2 * R) → Z)
    (hfbase : f ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = p)
    (hgbase : g ⟨p, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = q)
    (hfdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ η)
    (hgdist : ∀ x y, |dist (g x) (g y) - dist x y| ≤ η)
    (hfdense : ∀ y, y ∈ ball p (2 * R - η) → ∃ x, dist (f x) y ≤ η)
    (hgdense : ∀ z, z ∈ ball q (2 * R - η) → ∃ y, dist (g y) z ≤ η) :
    ∀ {C : Type*} [PseudoMetricSpace C] (u : X → C) (v : Y → C) (w : Z → C)
      (α β : ℝ), (∀ x : ball o (2 * R), dist (u x) (v (f x)) ≤ α) →
      (∀ y : ball p (2 * R), dist (v y) (w (g y)) ≤ β) →
      ∃ F : ball o R → Z,
      F ⟨o, by simpa using hR⟩ = q ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 4 * η) ∧
      (∀ z, z ∈ ball q (R - 4 * η) → ∃ x, dist (F x) z ≤ 4 * η) ∧
      ∀ x : ball o R, dist (u x) (w (F x)) ≤ α + β := by
  intro C _ u v w α β hcoordf hcoordg
  let inc : ball o R → ball o (2 * R) :=
    Set.inclusion (ball_subset_ball (by linarith))
  have himage (x : ball o R) : f (inc x) ∈ ball p (2 * R) := by
    have hh := (abs_le.mp (hfdist (inc x)
      ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩)).2
    rw [hfbase] at hh
    change dist (f (inc x)) p - dist (x : X) o ≤ η at hh
    have hx : dist (x : X) o < R := x.property
    change dist (f (inc x)) p < 2 * R
    linarith
  let F : ball o R → Z := fun x => g ⟨f (inc x), himage x⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · change g ⟨f (inc ⟨o, _⟩), _⟩ = q
    convert hgbase using 1
    congr 1
    exact Subtype.ext hfbase
  · intro x y
    have hf := abs_le.mp (hfdist (inc x) (inc y))
    have hg := abs_le.mp (hgdist ⟨f (inc x), himage x⟩ ⟨f (inc y), himage y⟩)
    change -η ≤ dist (f (inc x)) (f (inc y)) - dist (x : X) y ∧
      dist (f (inc x)) (f (inc y)) - dist (x : X) y ≤ η at hf
    change -η ≤ dist (F x) (F y) - dist (f (inc x)) (f (inc y)) ∧
      dist (F x) (F y) - dist (f (inc x)) (f (inc y)) ≤ η at hg
    apply abs_le.mpr
    change -(4 * η) ≤ dist (F x) (F y) - dist (x : X) y ∧
      dist (F x) (F y) - dist (x : X) y ≤ 4 * η
    constructor <;> linarith
  · intro z hz
    have hz' : dist z q < R - 4 * η := hz
    have hz2 : z ∈ ball q (2 * R - η) := by change dist z q < _; linarith
    obtain ⟨y, hy⟩ := hgdense z hz2
    have hgy := (abs_le.mp (hgdist y ⟨p, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩)).1
    rw [hgbase] at hgy
    change -η ≤ dist (g y) q - dist (y : Y) p at hgy
    have htri := dist_triangle (g y) z q
    have hyp : dist (y : Y) p < R - 2 * η := by linarith
    have hy2 : (y : Y) ∈ ball p (2 * R - η) := by change dist (y : Y) p < _; linarith
    obtain ⟨x, hx⟩ := hfdense y hy2
    have hfx := (abs_le.mp (hfdist x ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩)).1
    rw [hfbase] at hfx
    change -η ≤ dist (f x) p - dist (x : X) o at hfx
    have htri' := dist_triangle (f x) y p
    have hxR : (x : X) ∈ ball o R := by change dist (x : X) o < R; linarith
    let xR : ball o R := ⟨x, hxR⟩
    have hd := (abs_le.mp (hgdist ⟨f (inc xR), himage xR⟩ y)).2
    change dist (F xR) (g y) - dist (f x) y ≤ η at hd
    have ht := dist_triangle (F xR) (g y) z
    exact ⟨xR, by linarith⟩
  · intro x
    exact (dist_triangle (u x) (v (f (inc x))) (w (F x))).trans
      (add_le_add (hcoordf (inc x)) (hcoordg ⟨f (inc x), himage x⟩))

/-- Compose two pointed approximations using a radius buffer in both domains. -/
theorem exists_pointed_approximation_comp
    {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (o : X) (p : Y) (q : Z) (R η : ℝ) (hR : 0 < R) (hη : 0 < η) (hηR : η < R)
    (f : ball o (2 * R) → Y) (g : ball p (2 * R) → Z)
    (hfbase : f ⟨o, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = p)
    (hgbase : g ⟨p, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hR⟩ = q)
    (hfdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ η)
    (hgdist : ∀ x y, |dist (g x) (g y) - dist x y| ≤ η)
    (hfdense : ∀ y, y ∈ ball p (2 * R - η) → ∃ x, dist (f x) y ≤ η)
    (hgdense : ∀ z, z ∈ ball q (2 * R - η) → ∃ y, dist (g y) z ≤ η) :
    ∃ F : ball o R → Z,
      F ⟨o, by simpa using hR⟩ = q ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 4 * η) ∧
      ∀ z, z ∈ ball q (R - 4 * η) → ∃ x, dist (F x) z ≤ 4 * η := by
  obtain ⟨F, hF0, hFd, hFden, _⟩ := exists_pointed_approximation_comp_preserving
    o p q R η hR hη hηR f g hfbase hgbase hfdist hgdist hfdense hgdense
    (fun _ : X => (0 : ℝ)) (fun _ : Y => (0 : ℝ)) (fun _ : Z => (0 : ℝ))
    0 0 (by intro x; simp) (by intro y; simp)
  exact ⟨F, hF0, hFd, hFden⟩

/-- One approximation on an expanding ball at each index suffices for pointed convergence. -/
theorem tendstoPointedGromovHausdorff_of_expanding_approximations
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y : Type*} [PseudoMetricSpace Y] (p : Y)
    (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, ball (o n) (R n) → Y)
    (hbase : ∀ n, F n ⟨o n, by simpa using hR n⟩ = p)
    (hdist : ∀ n x y, |dist (F n x) (F n y) - dist x y| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball p (R n - δ n) → ∃ x, dist (F n x) y ≤ δ n) :
    TendstoPointedGromovHausdorff X o p := by
  intro r hr ε hε
  filter_upwards [hRtop.eventually_gt_atTop (r + 1),
    hδ.eventually_lt_const (show 0 < ε / 4 by positivity),
    hδ.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn hnε hnδ
  let inc : ball (o n) r → ball (o n) (R n) :=
    Set.inclusion (ball_subset_ball (by linarith))
  refine ⟨fun x => F n (inc x), hbase n, ?_, ?_⟩
  · intro x y
    have hh := hdist n (inc x) (inc y)
    change |dist (F n (inc x)) (F n (inc y)) - dist x y| ≤ δ n at hh
    exact hh.trans (by linarith)
  · intro y hy
    have hy' : dist y p < r - ε := hy
    have hyR : y ∈ ball p (R n - δ n) := by change dist y p < _; linarith
    obtain ⟨x, hx⟩ := hdense n y hyR
    have hd := (abs_le.mp (hdist n x ⟨o n, by simpa using hR n⟩)).1
    rw [hbase n] at hd
    change -(δ n) ≤ dist (F n x) p - dist (x : X n) (o n) at hd
    have ht := dist_triangle (F n x) y p
    have hxr : (x : X n) ∈ ball (o n) r := by change dist (x : X n) (o n) < r; linarith
    exact ⟨⟨x, hxr⟩, hx.trans (by linarith)⟩

/-- Approximations on expanding balls transfer pointed convergence through
varying intermediate spaces, without changing the index of that convergence. -/
theorem tendstoPointedGromovHausdorff_of_approximation_chain
    (X Y : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, PseudoMetricSpace (Y n)]
    (o : ∀ n, X n) (p : ∀ n, Y n) {Z : Type*} [PseudoMetricSpace Z] (q : Z)
    (h : TendstoPointedGromovHausdorff Y p q)
    (R δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRtop : Tendsto R atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (F : ∀ n, ball (o n) (R n) → Y n)
    (hbase : ∀ n, F n ⟨o n, by simpa using hR n⟩ = p n)
    (hdist : ∀ n x y, |dist (F n x) (F n y) - dist x y| ≤ δ n)
    (hdense : ∀ n y, y ∈ ball (p n) (R n - δ n) → ∃ x, dist (F n x) y ≤ δ n) :
    TendstoPointedGromovHausdorff X o q := by
  intro r hr ε hε
  let η := min (r / 2) (ε / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηε : 4 * η ≤ ε := by have hh := min_le_right (r / 2) (ε / 4); dsimp [η]; linarith
  filter_upwards [hRtop.eventually_gt_atTop (4 * r + 1),
    hδ.eventually_lt_const (show 0 < η / 4 by positivity),
    h (2 * r) (by positivity) η hη] with n hn hnδ hng
  obtain ⟨g, hgbase, hgdist, hgdense⟩ := hng
  let inc : ball (o n) (2 * r) → ball (o n) (R n) :=
    Set.inclusion (ball_subset_ball (by linarith))
  let f : ball (o n) (2 * r) → Y n := F n ∘ inc
  have hfbase : f ⟨o n, by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hr⟩ = p n :=
    hbase n
  have hfdist : ∀ x y, |dist (f x) (f y) - dist x y| ≤ η := by
    intro x y
    have hh := hdist n (inc x) (inc y)
    change |dist (f x) (f y) - dist x y| ≤ δ n at hh
    exact hh.trans (by linarith)
  have hfdense : ∀ y, y ∈ ball (p n) (2 * r - η) → ∃ x, dist (f x) y ≤ η := by
    intro y hy
    have hy' : dist y (p n) < 2 * r - η := hy
    have hyR : y ∈ ball (p n) (R n - δ n) := by change dist y (p n) < _; linarith
    obtain ⟨x, hx⟩ := hdense n y hyR
    have hh := (abs_le.mp (hdist n x ⟨o n, by simpa using hR n⟩)).1
    rw [hbase n] at hh
    change -(δ n) ≤ dist (F n x) (p n) - dist (x : X n) (o n) at hh
    have ht := dist_triangle (F n x) y (p n)
    have hxr : (x : X n) ∈ ball (o n) (2 * r) := by change dist (x : X n) (o n) < _; linarith
    exact ⟨⟨x, hxr⟩, hx.trans (by linarith)⟩
  obtain ⟨G, hGbase, hGdist, hGdense⟩ := exists_pointed_approximation_comp
    (o n) (p n) q r η hr hη hηr f g hfbase hgbase hfdist hgdist hfdense hgdense
  refine ⟨G, hGbase, fun x y => (hGdist x y).trans hηε, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hGdense y (ball_subset_ball (by linarith) hy)
  exact ⟨x, hx.trans hηε⟩
end Metric
