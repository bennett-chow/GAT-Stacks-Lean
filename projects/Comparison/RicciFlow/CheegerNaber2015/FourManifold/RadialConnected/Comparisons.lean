/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.MarkedMaps
import Mathlib.Topology.LocallyConstant.Basic

/-! Connected original collars control locally constant functions on an entire limit sphere. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Metric.ExpandingPointedComparisons
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] {b : Y} (C : ExpandingPointedComparisons o b)

/-- Small distortion transports a uniformly separated coloring to a locally constant map
on the connected original subset. The comparison map itself may be discontinuous. -/
theorem constant_on_connected_source {i : ℕ} {S : Set (X i)} (hS : IsPreconnected S)
    (hball : S ⊆ ball (o i) (C.radius i)) {T : Set Y} (hmap : MapsTo (C.map i) S T)
    {Z : Type*} (f : Y → Z) {ε : ℝ} (hε : C.error i < ε)
    (hf : ∀ a ∈ T, ∀ b ∈ T, dist a b < ε → f a = f b) :
    ∀ a ∈ S, ∀ b ∈ S, f (C.map i a) = f (C.map i b) := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let F (x : S) := f (C.map i x.val)
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [ball_mem_nhds x (sub_pos.mpr hε)] with y hy
    have hh := (abs_le.mp (C.distortion i _ (hball y.property) _ (hball x.property))).2
    exact hf _ (hmap y.property) _ (hmap x.property) (by
      change dist (y.val) (x.val) < ε-C.error i at hy
      linarith)
  intro a ha b hb
  exact hF.apply_eq_of_preconnectedSpace (⟨a,ha⟩ : S) ⟨b,hb⟩

/-- Points of the entire limiting sphere can be lifted into the middle of the moving
source collars when their uniformly positive radii converge. -/
theorem exists_collar_lifts {s : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r))
    {K : ∀ i, Set (X i)} (hin : ∀ᶠ i in atTop, ∀ y : X i,
      7 * s i / 8 ≤ dist y (o i) → dist y (o i) ≤ 9 * s i / 8 → y ∈ K i)
    {y : Y} (hy : dist y b = r) :
    ∃ q : ∀ i, X i, (∀ᶠ i in atTop, q i ∈ K i) ∧
      ∀ᶠ i in atTop, dist (C.map i (q i)) y ≤ C.error i := by
  obtain ⟨q,hq,hb,_⟩ := C.exists_recentered_lifts y
  have hmap : Tendsto (fun i => C.map i (q i)) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hb,C.error_zero.eventually_lt_const hε] with i ha hc
    exact ha.trans_lt hc
  have hbase : Tendsto (fun i => C.map i (o i)) atTop (𝓝 b) := by
    simpa only [C.base] using (tendsto_const_nhds (x := b) (f := atTop (α := ℕ)))
  have hdist := C.tendsto_dist_of_convergent_lifts hq (B := 0)
    (Eventually.of_forall fun i => (dist_self (o i)).le) hmap hbase
  rw [hy] at hdist
  have h₁ := ((hs.const_mul 7).div_const 8).eventually_lt hdist (by linarith)
  have h₂ := hdist.eventually_lt ((hs.const_mul 9).div_const 8) (by linarith)
  exact ⟨q,by filter_upwards [hin,h₁,h₂] with i hi h₁ h₂; exact hi _ h₁.le h₂.le,hb⟩

include C in
/-- A single original connected collar, at scales bounded away from zero, detects every
locally constant color on the whole sphere of the limiting radius. -/
theorem constant_on_sphere_of_connected_collars {s : ℕ → ℝ} {r l : ℝ} (hl : 0 < l)
    (hr : r ∈ Icc l (1 / 4 : ℝ)) (hs : Tendsto s atTop (𝓝 r))
    (hs' : ∀ i, s i ∈ Icc l (1 / 4 : ℝ)) {K : ∀ i, Set (X i)}
    (hK : ∀ i, IsPreconnected (K i))
    (hin : ∀ i (x : X i), 7 * s i / 8 ≤ dist x (o i) → dist x (o i) ≤ 9 * s i / 8 → x ∈ K i)
    (hout : ∀ i (x : X i), x ∈ K i → s i / 4 ≤ dist x (o i) ∧ dist x (o i) ≤ 3 * s i)
    {Z : Type*} (f : Y → Z) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ x, dist x b ∈ Icc (l / 8) 1 → ∀ y, dist y b ∈ Icc (l / 8) 1 →
      dist x y < ε → f x = f y) :
    ∀ x, dist x b = r → ∀ y, dist y b = r → f x = f y := by
  intro x hx y hy
  obtain ⟨a,ha,ha'⟩ := C.exists_collar_lifts (hl.trans_le hr.1) hs (.of_forall hin) hx
  obtain ⟨d,hd,hd'⟩ := C.exists_collar_lifts (hl.trans_le hr.1) hs (.of_forall hin) hy
  obtain ⟨i,hi,he,hl',h₁,ha,hd,ha',hd'⟩ := ((C.radius_top.eventually_gt_atTop 1).and
    ((C.error_zero.eventually_lt_const hε).and
      ((C.error_zero.eventually_lt_const (by linarith : 0 < l / 8)).and
        ((C.error_zero.eventually_lt_const (by norm_num : (0 : ℝ)<1 / 4)).and
          (ha.and (hd.and (ha'.and hd'))))))).exists
  let U := {z : Y | dist z b ∈ Icc (l / 8) 1}
  have hball : K i ⊆ ball (o i) (C.radius i) := by
    intro z hz
    exact (show dist z (o i) ≤ 1 by linarith [(hout i z hz).2,(hs' i).2]).trans_lt hi
  have hmap : MapsTo (C.map i) (K i) U := by
    intro z hz
    have h := abs_le.mp (C.distortion i z (hball hz) _ (mem_ball_self (C.radius_pos i)))
    rw [C.base] at h
    have hd := hout i z hz
    exact ⟨by linarith [h.1,hd.1,(hs' i).1],by linarith [h.2,hd.2,(hs' i).2]⟩
  have hxy : r ∈ Icc (l / 8) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hc := C.constant_on_connected_source (hK i) hball hmap f he hf _ ha _ hd
  exact (hf _ (hmap ha) x (hx ▸ hxy) (ha'.trans_lt he)).symm.trans
    (hc.trans (hf _ (hmap hd) y (hy ▸ hxy) (hd'.trans_lt he)))

end Metric.ExpandingPointedComparisons
