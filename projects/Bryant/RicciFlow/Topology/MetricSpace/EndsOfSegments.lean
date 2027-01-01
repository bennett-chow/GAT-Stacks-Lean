/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Connected.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One end from an upper bound for the potential average on minimizing segments

A long minimizing segment crossing a fixed compact region spends its last
quarter far from that region after restriction to a symmetric subsegment.
A proper potential then violates any fixed bound on its excess average.
The proof uses finite segments and applies directly to metric spaces.
-/
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- An upper mean bound on a symmetric arclength segment prevents its two arms
from both being long while its midpoint stays in a fixed compact set. -/
theorem exists_radius_excluding_bounded_segment_means [ProperSpace X]
    (o : X) (f : X → ℝ) (hf : Continuous f) (hexh : Tendsto f (cocompact X) atTop)
    (K : Set X) (hK : IsCompact K) (C : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ γ : ℝ → X, γ R ∈ K →
      (∀ u ∈ Icc 0 (2 * R), ∀ v ∈ Icc 0 (2 * R), dist (γ u) (γ v) = |u - v|) →
      (2 * R) * (f (γ R) + C) < ∫ t in 0..2 * R, f (γ t) := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨U, hU⟩ := (hK.image hf).bddAbove
  obtain ⟨K₀, hK₀, hpos⟩ := mem_cocompact.mp (hexh.eventually_ge_atTop 0)
  obtain ⟨b, hbK⟩ := (hK₀.image hf).bddBelow
  let m := min b 0
  have hm (x : X) : m ≤ f x := by
    by_cases hx : x ∈ K₀
    · exact (min_le_left _ _).trans (hbK (mem_image_of_mem f hx))
    · exact (min_le_right _ _).trans (hpos hx)
  let A := 4 * (U + C) - 3 * m + 1
  obtain ⟨K₁, hK₁, hhi⟩ := mem_cocompact.mp (hexh.eventually_ge_atTop A)
  obtain ⟨D, hD⟩ := hK₁.isBounded.subset_closedBall o
  let R := 2 * (|B| + |D| + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro γ hc hdist
  have hcont : ContinuousOn γ (Icc 0 (2 * R)) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simp [hdist x hx y hy, Real.dist_eq]
  let mid := 3 * R / 2
  have h0m : 0 ≤ mid := by dsimp [mid]; positivity
  have hm2 : mid ≤ 2 * R := by dsimp [mid]; linarith
  have hxhi (t : ℝ) (ht : t ∈ Icc mid (2 * R)) : A ≤ f (γ t) := by
    apply hhi
    intro hx
    have ht' : t ∈ Icc 0 (2 * R) := ⟨h0m.trans ht.1, ht.2⟩
    have hd := hdist t ht' R ⟨hR.le, by linarith⟩
    have hh := dist_triangle_right (γ t) (γ R) o
    have hc' := mem_closedBall.mp (hB hc)
    have htB := mem_closedBall.mp (hD hx)
    rw [hd, abs_of_nonneg (by dsimp [mid] at ht; linarith [ht.1])] at hh
    dsimp [mid, R] at ht
    dsimp [R] at hh
    linarith [ht.1, le_abs_self B, le_abs_self D]
  have hφ : ContinuousOn (fun t => f (γ t)) (Icc 0 (2 * R)) := hf.comp_continuousOn hcont
  have hi₁ := (hφ.mono (Icc_subset_Icc_right hm2)).intervalIntegrable_of_Icc (μ := volume) h0m
  have hi₂ := (hφ.mono (Icc_subset_Icc_left h0m)).intervalIntegrable_of_Icc (μ := volume) hm2
  have hlo := intervalIntegral.integral_mono_on (μ := volume) h0m
    (intervalIntegrable_const (μ := volume) (a := 0) (b := mid) (c := m)) hi₁
    (fun t _ => hm (γ t))
  have hhi' := intervalIntegral.integral_mono_on (μ := volume) hm2
    (intervalIntegrable_const (μ := volume) (a := mid) (b := 2 * R) (c := A)) hi₂ hxhi
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi'
  have hcU := hU (mem_image_of_mem f hc)
  dsimp [mid, A] at hlo hhi'
  nlinarith [mul_le_mul_of_nonneg_left hcU hR.le]

private theorem exists_preconnected_containing_exterior_on [ProperSpace X]
    (o : X) (f : X → ℝ) (hf : Continuous f) (hexh : Tendsto f (cocompact X) atTop)
    (D : Set X) (C : ℝ) (hseg : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      ∃ (γ : ℝ → X) (L : ℝ), 0 < L ∧ γ 0 = x ∧ γ L = y ∧
      (∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, dist (γ u) (γ v) = |u - v|) ∧
      ∀ c R : ℝ, 0 < R → R ≤ c → c + R ≤ L →
        (∫ t in 0..2 * R, f (γ (c - R + t))) ≤ (2 * R) * (f (γ c) + C)) :
    ∀ U ∈ cocompact X, ∃ V ∈ cocompact X, IsOpen V ∧
      ∃ W ⊆ U, IsPreconnected W ∧ V ∩ D ⊆ W := by
  intro U hU
  obtain ⟨K, hK, hKU⟩ := mem_cocompact.mp hU
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨R, hR, hlong⟩ := exists_radius_excluding_bounded_segment_means o f hf hexh K hK C
  let V := (closedBall o (B + R))ᶜ
  have hV : V ∈ cocompact X := (isCompact_closedBall o _).compl_mem_cocompact
  by_cases hne : (V ∩ D).Nonempty
  · obtain ⟨x, hx, hxD⟩ := hne
    refine ⟨V,hV,isClosed_closedBall.isOpen_compl,connectedComponentIn U x,
      connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn, ?_⟩
    rintro y ⟨hy, hyD⟩
    have hnear (z : X) (hz : z ∈ V) : B + R < dist z o := lt_of_not_ge hz
    have hxU : x ∈ U := hKU (fun hk => by linarith [hnear x hx, mem_closedBall.mp (hB hk)])
    by_cases heq : x = y
    · exact heq ▸ mem_connectedComponentIn hxU
    obtain ⟨γ, L, hL, h0, h1, hd, hm⟩ := hseg x hxD y hyD heq
    have h0' : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
    have h1' : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
    have hsub : γ '' Icc 0 L ⊆ U := by
      rintro _ ⟨c, hc, rfl⟩
      apply hKU
      intro hk
      have hb := mem_closedBall.mp (hB hk)
      have hx' := dist_triangle x (γ c) o
      have hy' := dist_triangle y (γ c) o
      rw [← h0, hd 0 h0' c hc, zero_sub, abs_neg, abs_of_nonneg hc.1] at hx'
      rw [← h1, hd L h1' c hc, abs_of_nonneg (sub_nonneg.mpr hc.2)] at hy'
      rw [h0] at hx'
      rw [h1] at hy'
      have hRc : R ≤ c := by linarith [hnear x hx]
      have hcL : c + R ≤ L := by linarith [hnear y hy]
      let σ := fun t => γ (c - R + t)
      have hσ (t : ℝ) (ht : t ∈ Icc 0 (2 * R)) : c - R + t ∈ Icc 0 L :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hσc : σ R = γ c := by dsimp [σ]; rw [sub_add_cancel]
      have hbig := hlong σ (hσc ▸ hk) (fun u hu v hv => by
        dsimp [σ]; rw [hd _ (hσ u hu) _ (hσ v hv)]; congr 1; ring)
      rw [hσc] at hbig
      exact (not_lt_of_ge (hm c R hR hRc hcL)) hbig
    have hcont : ContinuousOn γ (Icc 0 L) := by
      apply LipschitzOnWith.continuousOn (K := 1)
      exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by simp [hd x hx y hy, Real.dist_eq]
    exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn ⟨0, h0', h0⟩ hsub
      ⟨L, h1', h1⟩
  · exact ⟨V, hV, isClosed_closedBall.isOpen_compl, ∅, empty_subset _, isPreconnected_empty,
      (not_nonempty_iff_eq_empty.mp hne).subset⟩

/-- Segment estimates on a dense subset of endpoints suffice for one end. The closure
of the connected set of regular endpoints stays inside a closed neighborhood of infinity. -/
theorem exists_preconnected_cocompact_of_segment_means_on_dense [ProperSpace X]
    (o : X) (f : X → ℝ) (hf : Continuous f) (hexh : Tendsto f (cocompact X) atTop)
    (D : Set X) (hD : Dense D) (C : ℝ) (hseg : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      ∃ (γ : ℝ → X) (L : ℝ), 0 < L ∧ γ 0 = x ∧ γ L = y ∧
      (∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, dist (γ u) (γ v) = |u - v|) ∧
      ∀ c R : ℝ, 0 < R → R ≤ c → c + R ≤ L →
        (∫ t in 0..2 * R, f (γ (c - R + t))) ≤ (2 * R) * (f (γ c) + C)) :
    ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W := by
  intro U hU
  obtain ⟨K,hK,hKU⟩ := mem_cocompact.mp hU
  obtain ⟨b,hb⟩ := hK.isBounded.subset_closedBall o
  let T := (ball o (b+1))ᶜ
  have hT : T ∈ cocompact X := mem_of_superset (isCompact_closedBall o (b+1)).compl_mem_cocompact
    (compl_subset_compl.mpr ball_subset_closedBall)
  have hTU : T ⊆ U := (compl_subset_compl.mpr (hb.trans
    (closedBall_subset_ball (lt_add_one b)))).trans hKU
  obtain ⟨V, hV, ho, W, hW, hc, hsub⟩ :=
    exists_preconnected_containing_exterior_on o f hf hexh D C hseg T hT
  refine ⟨closure W, mem_of_superset hV ?_,
    (closure_minimal hW isOpen_ball.isClosed_compl).trans hTU, hc.closure⟩
  intro x hx
  exact closure_mono hsub (ho.inter_closure ⟨hx,hD x⟩)

/-- A minimizing segment joining any two sufficiently distant points misses
the chosen compact core whenever its symmetric subsegments obey the upper
potential-mean estimate. Hence one connected component contains the entire
exterior of some ball. -/
theorem exists_preconnected_cocompact_of_segment_means [ProperSpace X]
    (o : X) (f : X → ℝ) (hf : Continuous f) (hexh : Tendsto f (cocompact X) atTop)
    (C : ℝ) (hseg : ∀ x y : X, x ≠ y → ∃ (γ : ℝ → X) (L : ℝ), 0 < L ∧ γ 0 = x ∧ γ L = y ∧
      (∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, dist (γ u) (γ v) = |u - v|) ∧
      ∀ c R : ℝ, 0 < R → R ≤ c → c + R ≤ L →
        (∫ t in 0..2 * R, f (γ (c - R + t))) ≤ (2 * R) * (f (γ c) + C)) :
    ∀ U ∈ cocompact X, ∃ W ∈ cocompact X, W ⊆ U ∧ IsPreconnected W := by
  exact exists_preconnected_cocompact_of_segment_means_on_dense o f hf hexh univ dense_univ C
    (fun x _ y _ => hseg x y)

end Metric
