/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ExtendedFamily

/-!
# Coherence of the extended planes

The source family is compared at twice the working radius. This retains
admissibility when smoothing lowers the original cutoff and supplies enough
room for the replacement seed scale, which can exceed 1. Inner intersections
are derived from the source coherence before restricting the clipping ball.
-/
open Set Metric
open scoped NNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

private theorem extended_query_source_data
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {u x z : E} {r A B t : ℝ} (hu : u ∈ ball (0 : E) 1)
    (hxu : dist x u ≤ r / 250)
    (hr : 0 < r) (hA : 10 ≤ A) (hAB : 1000 * A ≤ B) (hrA : r < 2 * A)
    (hz : z ∈ ball x (A * r)) (hσt : σ z ≤ t)
    (htlow : r / A < t) (htAr : t < A * r) :
    ∃ y ∈ ball u (B * (2 * r)) ∩ ball 0 1, ∃ s,
      max (c y) ((2 * r) / B) < s ∧
      s < min (B * (2 * r)) 2 ∧
      Reifenberg.extendedPlane c L σ z t = L y s := by
  have hA0 : 0 < A := by linarith
  have ht0 : 0 < t := (div_pos hr hA0).trans htlow
  have htr : r < t * A := (div_lt_iff₀ hA0).mp htlow
  have hB0 : 0 < B := by linarith
  have hBr := mul_le_mul_of_nonneg_right hAB hr.le
  have htB := mul_le_mul_of_nonneg_left hAB ht0.le
  by_cases hsmall : t < 1 / 1000
  · obtain ⟨y, hy, hcy, hzy, he⟩ := Reifenberg.extendedPlane_eq_source L hcenter hσt hsmall
    have hR : dist y u < B * (2 * r) := by
      have hdist := dist_triangle y z x
      have hdist' := dist_triangle y x u
      rw [dist_comm y z] at hdist
      have hz' : dist z x < A * r := hz
      nlinarith
    refine ⟨y, ⟨hR, hy⟩, 1000 * t, ?_, ?_, he⟩
    · apply max_lt
      · linarith
      · apply (div_lt_iff₀ hB0).mpr
        nlinarith
    · apply lt_min
      · nlinarith
      · linarith
  · have hlarge : 1 / 1000 ≤ t := le_of_not_gt hsmall
    obtain ⟨hs1, hsc, hs2, _hsmeet⟩ := hF.seed_scale_properties
    have hR : 2 < B * (2 * r) := by
      nlinarith
    have hu0 : dist (0 : E) u < 1 := by simpa only [mem_ball, dist_comm] using hu
    refine ⟨0, ⟨hu0.trans (by linarith), mem_ball_self (by norm_num)⟩,
      (c 0 + 2) / 2, ?_, ?_, Reifenberg.extendedPlane_eq_seed c L σ z hlarge⟩
    · apply max_lt hsc
      apply (div_lt_iff₀ hB0).mpr
      nlinarith
    · exact lt_min (hs2.trans hR) hs2

/-- The intended 2r nonemptiness radius for every admissible query over B₂.
Both the small source branch and the seed branch are justified by original
family data. This is a plane statement, not yet a submanifold statement. -/
theorem extendedPlane_intersects
    (hδ : (δ : ℝ) ≤ 1 / 8)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x : E} {r : ℝ} (hx : x ∈ ball (0 : E) 2) (hr : 0 < r) (hσr : σ x ≤ r) :
    ((Reifenberg.extendedPlane c L σ x r : Set E) ∩ ball x (2 * r)).Nonempty := by
  by_cases hr2 : 2 ≤ r
  · rw [Reifenberg.extendedPlane_eq_seed c L σ x (by linarith)]
    obtain ⟨_h₁, _h₂, hs, a, haL, ha⟩ := hF.seed_scale_properties
    refine ⟨a, haL, ?_⟩
    have ha' : dist a 0 < (c 0 + 2) / 2 := ha
    have hx' : dist x 0 < 2 := hx
    have ht := dist_triangle a 0 x
    rw [dist_comm (0 : E) x] at ht
    change dist a x < 2 * r
    linarith
  have hrsmall : r < 2 := lt_of_not_ge hr2
  obtain ⟨u, hu, hcu, hxu⟩ := hcenter x (by linarith)
  have hcu' : c u ≤ r := hcu.trans hσr
  have hxu' : dist x u ≤ r / 250 := hxu.trans (by linarith)
  obtain ⟨y, hy, s, hl, hh, he⟩ := hF.extended_query_source_data hcenter hu hxu'
    hr (A := 10) (B := (10 : ℝ) ^ 13) (by norm_num) (by norm_num) (by linarith)
    (mem_ball_self (by positivity)) hσr (by linarith) (by linarith)
  let s₀ := min (3 * r / 2) ((c u + 2) / 2)
  have hc := hF.cutoff_bounds u hu
  have hs₀c : c u < s₀ := lt_min (by linarith) (by linarith [hc.2])
  have hs₀0 : 0 < s₀ := hc.1.trans_lt hs₀c
  have hs₀2 : s₀ < 2 := (min_le_right _ _).trans_lt (by linarith [hc.2])
  have hs₀r : s₀ ≤ 3 * r / 2 := min_le_left _ _
  have hlow : (2 * r) / (10 : ℝ) ^ 13 < s₀ := by
    apply lt_min <;> norm_num <;> linarith [hc.1]
  have hupper : s₀ < (10 : ℝ) ^ 13 * (2 * r) := by norm_num; linarith
  have huwin : u ∈ ball u ((10 : ℝ) ^ 13 * (2 * r)) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hu⟩
  have hcomp := hF.coherent u hu (2 * r) (by positivity) (by linarith)
    u huwin y hy s₀ s (max_lt hs₀c hlow) (lt_min hupper hs₀2) hl hh
  obtain ⟨a, haL, har⟩ := hF.intersects u hu s₀ hs₀0 hs₀c.le hs₀2.le
  have hS : (((L u s₀ : Set E) ∩ ball u ((10 : ℝ) ^ 13 * (2 * r))) ∩
      ball u (3 * r / 2)).Nonempty :=
    ⟨a, ⟨haL, ball_subset_ball hupper.le har⟩, ball_subset_ball hs₀r har⟩
  obtain ⟨b, hb, hbr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
    (mul_nonneg δ.coe_nonneg (by positivity : 0 ≤ 2 * r)) hS hcomp
  rw [he]
  refine ⟨b, hb.1, ?_⟩
  have hb' : dist b u < 3 * r / 2 + (δ : ℝ) * (2 * r) := hbr
  have hδr := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ 2 * r)
  have hdist := dist_triangle b u x
  rw [dist_comm u x] at hdist
  change dist b x < 2 * r
  linarith

end Normed
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Coherence of the actual extended planes from an admissible nearby source
base. The local source bound is tested at radius 2r in a window at least 1000
times wider; the clipping cost is explicit. -/
theorem extendedPlane_coherent_of_local_bound
    {η : ℝ≥0} (hη : (η : ℝ) ≤ 1 / 4)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {u x z₁ z₂ : E} {r A B t₁ t₂ : ℝ}
    (hu : u ∈ ball (0 : E) 1) (hxu : dist x u ≤ r / 250)
    (hr : 0 < r) (hcr : c u ≤ 2 * r) (hA : 10 ≤ A) (hAB : 1000 * A ≤ B)
    (hlocal : ∀ y₁ ∈ ball u (B * (2 * r)) ∩ ball 0 1,
      ∀ y₂ ∈ ball u (B * (2 * r)) ∩ ball 0 1, ∀ s₁ s₂,
      max (c y₁) ((2 * r) / B) < s₁ → s₁ < min (B * (2 * r)) 2 →
      max (c y₂) ((2 * r) / B) < s₂ → s₂ < min (B * (2 * r)) 2 →
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball u (B * (2 * r)))
        ((L y₂ s₂ : Set E) ∩ ball u (B * (2 * r))) ≤ ENNReal.ofReal ((η : ℝ) * (2 * r)))
    (hz₁ : z₁ ∈ ball x (A * r)) (hz₂ : z₂ ∈ ball x (A * r))
    (hσ₁ : σ z₁ ≤ t₁) (ht₁ : r / A < t₁) (ht₁' : t₁ < A * r)
    (hσ₂ : σ z₂ ≤ t₂) (ht₂ : r / A < t₂) (ht₂' : t₂ < A * r) :
    hausdorffEDist ((Reifenberg.extendedPlane c L σ z₁ t₁ : Set E) ∩ ball x (A * r))
      ((Reifenberg.extendedPlane c L σ z₂ t₂ : Set E) ∩ ball x (A * r)) ≤
      ENNReal.ofReal (8 * (η : ℝ) * r) := by
  have hA0 : 0 < A := by linarith
  by_cases hlarge : A / 1000 ≤ r
  · have hthreshold : 1 / 1000 ≤ r / A := (le_div_iff₀ hA0).mpr (by linarith)
    rw [Reifenberg.extendedPlane_eq_seed c L σ z₁ (hthreshold.trans ht₁.le),
      Reifenberg.extendedPlane_eq_seed c L σ z₂ (hthreshold.trans ht₂.le),
      hausdorffEDist_self]
    exact zero_le
  have hrA : r < 2 * A := by linarith [lt_of_not_ge hlarge]
  have hB0 : 0 < B := by linarith
  have hBr := mul_le_mul_of_nonneg_right hAB hr.le
  have hbase : 0 < 2 * r := by positivity
  obtain ⟨y₁, hy₁, s₁, hl₁, hh₁, he₁⟩ := hF.extended_query_source_data
    hcenter hu hxu hr hA hAB hrA hz₁ hσ₁ ht₁ ht₁'
  obtain ⟨y₂, hy₂, s₂, hl₂, hh₂, he₂⟩ := hF.extended_query_source_data
    hcenter hu hxu hr hA hAB hrA hz₂ hσ₂ ht₂ ht₂'
  have hH := hlocal y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
  have hs₁ : 0 < s₁ := (by positivity : 0 < (2 * r) / B).trans
    ((le_max_right _ _).trans_lt hl₁)
  have hs₂ : 0 < s₂ := (by positivity : 0 < (2 * r) / B).trans
    ((le_max_right _ _).trans_lt hl₂)
  let : FiniteDimensional ℝ (L y₁ s₁).direction :=
    (hF.dimension y₁ hy₁.2 s₁ hs₁ ((le_max_left _ _).trans hl₁.le)
      (hh₁.le.trans (min_le_right _ _))).1
  let : FiniteDimensional ℝ (L y₂ s₂).direction :=
    (hF.dimension y₂ hy₂.2 s₂ hs₂ ((le_max_left _ _).trans hl₂.le)
      (hh₂.le.trans (min_le_right _ _))).1
  let s₀ := min (3 * r) ((c u + 2) / 2)
  have hcu := hF.cutoff_bounds u hu
  have hs₀c : c u < s₀ := lt_min (by linarith) (by linarith [hcu.2])
  have hs₀0 : 0 < s₀ := hcu.1.trans_lt hs₀c
  have hs₀2 : s₀ < 2 := (min_le_right _ _).trans_lt (by linarith [hcu.2])
  have hs₀r : s₀ ≤ 3 * r := min_le_left _ _
  have hlow : (2 * r) / B < s₀ := by
    apply lt_min
    · apply (div_lt_iff₀ hB0).mpr
      nlinarith
    · apply (div_lt_iff₀ hB0).mpr
      have hseed : 1 ≤ (c u + 2) / 2 := by linarith [hcu.1]
      nlinarith
  have hupper : s₀ < B * (2 * r) := by
    nlinarith
  have huwin : u ∈ ball u (B * (2 * r)) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hu⟩
  obtain ⟨a, haL, has⟩ := hF.intersects u hu s₀ hs₀0 hs₀c.le hs₀2.le
  have har : a ∈ ball u (3 * r) := ball_subset_ball hs₀r has
  have haB : a ∈ ball u (B * (2 * r)) :=
    ball_subset_ball hupper.le has
  have hinner (y : E) (hy : y ∈ ball u (B * (2 * r)) ∩ ball 0 1)
      (s : ℝ) (hl : max (c y) ((2 * r) / B) < s)
      (hh : s < min (B * (2 * r)) 2) :
      ((L y s : Set E) ∩ ball x (A * r / 2)).Nonempty := by
    have hcomp := hlocal u huwin y hy s₀ s
      (max_lt hs₀c hlow) (lt_min hupper hs₀2) hl hh
    have hS : (((L u s₀ : Set E) ∩ ball u (B * (2 * r))) ∩
        ball u (3 * r)).Nonempty := ⟨a, ⟨haL, haB⟩, har⟩
    obtain ⟨b, hb, hbr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
      (mul_nonneg η.coe_nonneg hbase.le) hS hcomp
    refine ⟨b, hb.1, ?_⟩
    have hb' : dist b u < 3 * r + (η : ℝ) * (2 * r) := hbr
    have hδr := mul_le_mul_of_nonneg_right hη hbase.le
    have hAr := mul_le_mul_of_nonneg_right hA hr.le
    have hdist := dist_triangle b u x
    rw [dist_comm u x] at hdist
    change dist b x < A * r / 2
    linarith
  obtain ⟨a₁, ha₁⟩ := hinner y₁ hy₁ s₁ hl₁ hh₁
  obtain ⟨a₂, ha₂⟩ := hinner y₂ hy₂ s₂ hl₂ hh₂
  have hball : ball x (A * r) ⊆ ball u (B * (2 * r)) := by
    intro z hz
    have hz' : dist z x < A * r := hz
    have hdist := dist_triangle z x u
    change dist z u < B * (2 * r)
    nlinarith
  have h := (L y₁ s₁).hausdorffEDist_inter_ball_le_of_subset (L y₂ s₂)
    (mul_pos hA0 hr) (mul_nonneg η.coe_nonneg hbase.le) ha₁ ha₂ hball hH
  rw [he₁, he₂]
  convert h using 1
  congr 1
  ring

/-- Coherence of the actual extended planes from an admissible nearby source
base. The source is tested at radius 2r and the clipping cost is explicit. -/
theorem extendedPlane_coherent_of_base
    (hδ : (δ : ℝ) ≤ 1 / 4)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {u x z₁ z₂ : E} {r A t₁ t₂ : ℝ}
    (hu : u ∈ ball (0 : E) 1) (hxu : dist x u ≤ r / 250)
    (hr : 0 < r) (hcr : c u ≤ 2 * r) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10)
    (hz₁ : z₁ ∈ ball x (A * r)) (hz₂ : z₂ ∈ ball x (A * r))
    (hσ₁ : σ z₁ ≤ t₁) (ht₁ : r / A < t₁) (ht₁' : t₁ < min (A * r) 2)
    (hσ₂ : σ z₂ ≤ t₂) (ht₂ : r / A < t₂) (ht₂' : t₂ < min (A * r) 2) :
    hausdorffEDist ((Reifenberg.extendedPlane c L σ z₁ t₁ : Set E) ∩ ball x (A * r))
      ((Reifenberg.extendedPlane c L σ z₂ t₂ : Set E) ∩ ball x (A * r)) ≤
      ENNReal.ofReal (8 * (δ : ℝ) * r) := by
  exact hF.extendedPlane_coherent_of_local_bound hδ hcenter hu hxu hr hcr hA
    (B := (10 : ℝ) ^ 13) (by norm_num at hAmax ⊢; linarith)
    (hF.coherent u hu (2 * r) (by positivity) hcr)
    hz₁ hz₂ hσ₁ ht₁ (ht₁'.trans_le (min_le_left _ _))
    hσ₂ ht₂ (ht₂'.trans_le (min_le_left _ _))

/-- On B₂, every admissible smoothed-scale base has an admissible original
comparison center. The resulting extended coherence has error at most 8δ. -/
theorem extendedPlane_coherent
    (hδ : (δ : ℝ) ≤ 1 / 4)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x z₁ z₂ : E} {r A t₁ t₂ : ℝ}
    (hx : x ∈ ball (0 : E) 2) (hr : 0 < r) (hσr : σ x ≤ r)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 10)
    (hz₁ : z₁ ∈ ball x (A * r)) (hz₂ : z₂ ∈ ball x (A * r))
    (hσ₁ : σ z₁ ≤ t₁) (ht₁ : r / A < t₁) (ht₁' : t₁ < min (A * r) 2)
    (hσ₂ : σ z₂ ≤ t₂) (ht₂ : r / A < t₂) (ht₂' : t₂ < min (A * r) 2) :
    hausdorffEDist ((Reifenberg.extendedPlane c L σ z₁ t₁ : Set E) ∩ ball x (A * r))
      ((Reifenberg.extendedPlane c L σ z₂ t₂ : Set E) ∩ ball x (A * r)) ≤
      ENNReal.ofReal (8 * (δ : ℝ) * r) := by
  have hbase : ∃ u ∈ ball (0 : E) 1, c u ≤ 2 * r ∧ dist x u ≤ r / 250 := by
    by_cases hsmall : σ x < 2000
    · obtain ⟨u, hu, hcu, hxu⟩ := hcenter x hsmall
      exact ⟨u, hu, by linarith, hxu.trans (by linarith)⟩
    · have hc0 := hF.cutoff_bounds 0 (mem_ball_self (by norm_num))
      have hrlarge : 2000 ≤ r := (le_of_not_gt hsmall).trans hσr
      have hx' : dist x 0 < 2 := hx
      exact ⟨0, mem_ball_self (by norm_num), by linarith [hc0.2], by linarith⟩
  obtain ⟨u, hu, hcu, hxu⟩ := hbase
  exact hF.extendedPlane_coherent_of_base hδ hcenter hu hxu hr hcu hA hAmax
    hz₁ hz₂ hσ₁ ht₁ ht₁' hσ₂ ht₂ ht₂'

end InnerProduct
end IsReifenbergSubspaceFamily
