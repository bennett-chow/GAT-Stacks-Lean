/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.MetricPacking
import CheegerColdingNaber.MeasureTheory.ContinuityBoxes
import CheegerColdingNaber.Topology.MetricSpace.BufferedCover

/-!
# Boundary-null anisotropic product covers

Independent nets at the longitudinal and transverse scales give a finite cover.
Transverse radii are chosen between half and the full requested scale to make
all box boundaries null. The multiplicity of the threefold enlarged boxes is
bounded solely by the explicit relative measure-growth coefficient, with no
aspect-ratio or absolute-volume factor. Deriving that growth bound for a Ricci
limit remains a geometric input, not a field in a new structure.
-/

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Compact product sets admit full open continuity boxes whose enlarged
coordinate boxes have multiplicity at most `441 * D²`, independently of `L / r`. -/
theorem exists_finite_anisotropic_continuity_cover
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    [IsOpenPosMeasure ν] [IsFiniteMeasureOnCompacts ν]
    {K : Set (ℝ × Y)} (hK : IsCompact K) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {D : ℝ≥0}
    (hgrowth : ∀ y, ν (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * ν (closedBall y (r / 6))) :
    ∃ (s : Finset (ℝ × Y)) (ρ : ℝ × Y → ℝ),
      (s : Set (ℝ × Y)) ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) ∧
      (∀ z ∈ s, ρ z ∈ Ioo (r / 2) r ∧ ν (ball z.2 (ρ z)) ≠ 0 ∧
        ν (ball z.2 (ρ z)) ≠ ⊤ ∧
        (volume.prod ν) (frontier (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z))) = 0) ∧
      K ⊆ ⋃ z ∈ s, Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z) ∧
      ∀ p : ℝ × Y,
        ((s.filter (fun z => |z.1 - p.1| ≤ 3 * L ∧ dist z.2 p.2 ≤ 3 * r)).card : ℝ≥0∞) ≤
          441 * (D : ℝ≥0∞) ^ 2 := by
  classical
  have hline (x : ℝ) : volume (closedBall x ((6 + 1) * (L / 2))) ≤
      (21 : ℝ≥0∞) * volume (closedBall x ((L / 2) / 3)) := by
    rw [Real.volume_closedBall, Real.volume_closedBall]
    have hc : (21 : ℝ≥0∞) = ENNReal.ofReal 21 := by norm_num
    rw [hc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 21)]
    apply le_of_eq
    congr 1
    ring
  obtain ⟨s, hsK, hscover, _, hsover⟩ :=
    exists_finset_cover_bounded_overlap_of_measure_growth (volume : Measure ℝ)
      (hK.image continuous_fst) (by positivity : 0 < L / 2) (D := 21) hline
  have htrans (y : Y) : ν (closedBall y ((6 + 1) * (r / 2))) ≤
      (D : ℝ≥0∞) * ν (closedBall y ((r / 2) / 3)) := by
    rw [show (6 + 1 : ℝ) * (r / 2) = 7 * r / 2 by ring,
      show (r / 2) / 3 = r / 6 by ring]
    exact hgrowth y
  obtain ⟨t, htK, htcover, _, htover⟩ :=
    exists_finset_cover_bounded_overlap_of_measure_growth ν
      (hK.image continuous_snd) (by positivity : 0 < r / 2) htrans
  have hradii (z : ℝ × Y) : ∃ ρ ∈ Ioo (r / 2) r,
      ν (ball z.2 ρ) ≠ 0 ∧ ν (ball z.2 ρ) ≠ ⊤ ∧
      (volume.prod ν) (frontier (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 ρ)) = 0 := by
    apply exists_product_box_null_frontier ν z.2 (by linarith)
      (measure_ball_pos ν z.2 (by positivity : 0 < r / 2)).ne'
      measure_ball_ne_top (z.1 - L) (z.1 + L) (by linarith)
  choose ρ hρ using hradii
  refine ⟨s ×ˢ t, ρ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hz
    have hh := Finset.mem_product.mp hz
    exact ⟨hsK hh.1, htK hh.2⟩
  · intro z _
    exact hρ z
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp
      (hscover.subset_iUnion_closedBall ⟨x, hx, rfl⟩)
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp
      (htcover.subset_iUnion_closedBall ⟨x, hx, rfl⟩)
    refine mem_iUnion₂.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
    constructor
    · change dist x.1 a ≤ L / 2 at hxa
      rw [Real.dist_eq] at hxa
      constructor <;> linarith [(abs_le.mp hxa).1, (abs_le.mp hxa).2]
    · change dist x.2 b ≤ r / 2 at hxb
      exact hxb.trans_lt (hρ (a, b)).1.1
  · intro p
    rw [Finset.filter_product (fun a : ℝ => |a - p.1| ≤ 3 * L)
      (fun y : Y => dist y p.2 ≤ 3 * r), Finset.card_product, Nat.cast_mul]
    have hsbound : ((s.filter (fun a => |a - p.1| ≤ 3 * L)).card : ℝ≥0∞) ≤ 441 := by
      calc
        _ ≤ (21 : ℝ≥0∞) ^ 2 := by
          simpa only [Real.dist_eq, ENNReal.coe_ofNat,
            show (6 : ℝ) * (L / 2) = 3 * L by ring] using hsover p.1
        _ = 441 := by norm_num
    have htbound : ((t.filter (fun y => dist y p.2 ≤ 3 * r)).card : ℝ≥0∞) ≤
        (D : ℝ≥0∞) ^ 2 := by
      simpa only [show (6 : ℝ) * (r / 2) = 3 * r by ring] using htover p.2
    exact mul_le_mul' hsbound htbound
end MeasureTheory

namespace MeasureTheory
open scoped ENNReal NNReal
open MeasureTheory.Measure

open Classical in
/-- Retain full continuity boxes meeting `K`, so their enlarged boxes stay in
`U`. The buffer uses the ordinary maximum product metric. Its topology agrees
with the Euclidean product topology; no ball from one metric is identified with
a ball from the other. The original multiplicity bound is preserved. -/
theorem exists_finite_anisotropic_continuity_cover_subset
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    [IsOpenPosMeasure ν] [IsFiniteMeasureOnCompacts ν]
    {K U : Set (ℝ × Y)} (hK : IsCompact K) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hbuffer : cthickening (4 * max L r) K ⊆ U) {D : ℝ≥0}
    (hgrowth : ∀ y, ν (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * ν (closedBall y (r / 6))) :
    ∃ (s : Finset (ℝ × Y)) (ρ : ℝ × Y → ℝ),
      (s : Set (ℝ × Y)) ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) ∧
      (∀ z ∈ s, ρ z ∈ Ioo (r / 2) r ∧ ν (ball z.2 (ρ z)) ≠ 0 ∧
        ν (ball z.2 (ρ z)) ≠ ⊤ ∧
        (volume.prod ν) (frontier (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z))) = 0) ∧
      K ⊆ ⋃ z ∈ s, Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z) ∧
      (∀ z ∈ s, Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r) ⊆ U) ∧
      ∀ p : ℝ × Y,
        ((s.filter (fun z => |z.1 - p.1| ≤ 3 * L ∧ dist z.2 p.2 ≤ 3 * r)).card : ℝ≥0∞) ≤
          441 * (D : ℝ≥0∞) ^ 2 := by
  classical
  obtain ⟨s, ρ, hsK, hρ, hcover, hover⟩ :=
    exists_finite_anisotropic_continuity_cover ν hK hL hr hgrowth
  let A (z : ℝ × Y) := Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (ρ z)
  let V (z : ℝ × Y) := Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r)
  have hA (z : ℝ × Y) (hz : z ∈ s) : A z ⊆ closedBall z (max L r) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_closedBall, Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩).trans (le_max_left _ _)
    · exact ((mem_ball.mp hb).le.trans (hρ z hz).1.2.le).trans (le_max_right _ _)
  have hV (z : ℝ × Y) (_hz : z ∈ s) : V z ⊆ closedBall z (3 * max L r) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_closedBall, Prod.dist_eq]
    apply max_le
    · rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  obtain ⟨t, hts, htcover, htU⟩ := exists_finset_subcover_of_cthickening_subset s A V id
    hcover hA hV (by linarith : max L r + 3 * max L r ≤ 4 * max L r) hbuffer
  refine ⟨t, ρ, fun z hz => hsK (hts hz), fun z hz => hρ z (hts hz), htcover, htU, ?_⟩
  intro p
  apply le_trans ?_ (hover p)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hts)
end MeasureTheory
