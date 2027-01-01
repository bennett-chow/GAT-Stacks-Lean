/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.LocalPackingFiniteness
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MetricPacking

/-! A finite ambient net bounds the larger-buffer packing mass under S3.
The net is constructed from compactness; no positive radius floor is assumed. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- A positive locally finite comparison measure bounds the size of a net
in the larger buffer. S3 bounds the mass of each covering ball. The actual
packing measure may have atoms and zero-radius Hausdorff mass. -/
theorem HasAdmissibleNeckPackingBounds.packingMeasure_buffer_le_of_growth
    (h : HasAdmissibleNeckPackingBounds N B)
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] {D : ℝ≥0}
    (hgrowth : ∀ x, ν (closedBall x (2 + 1 / 128)) ≤
      (D : ℝ≥0∞) * ν (closedBall x ((1 / 128) / 3))) :
    neckPackingMeasure k N.centers N.radius (ball p (31 / 16)) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * B) := by
  classical
  let μ := neckPackingMeasure k N.centers N.radius
  let K := N.centers ∩ closedBall p (31 / 16)
  have hK : IsCompact K := N.compact_centers_inter_closedBall (by norm_num)
  let σ : ℝ≥0 := ⟨(1 : ℝ) / 128, by norm_num⟩
  have hσ : σ ≠ 0 := by
    intro hh
    have hh' := congrArg (fun t : ℝ≥0 => (t : ℝ)) hh
    change (1 : ℝ) / 128 = 0 at hh'
    norm_num at hh'
  have hσE : (σ : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 128) :=
    (ENNReal.ofReal_coe_nnreal (p := σ)).symm
  obtain ⟨s, hsK, hssep, hscover⟩ := hK.exists_finset_isSeparated_isCover hσ
  have hcard : (s.card : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 2 := by
    apply card_le_of_separated_subset_closedBall_of_measure_growth ν
      (by norm_num : (0 : ℝ) < 1 / 128) (A := 256)
      (fun x => by convert hgrowth x using 1; norm_num) p s
    · intro x hx
      have hh : dist x p ≤ 31 / 16 := (hsK hx).2
      norm_num
      linarith
    · intro x hx y hy hxy
      have hh := hssep hx hy hxy
      have hh' : ENNReal.ofReal (1 / 128 : ℝ) < ENNReal.ofReal (dist x y) := by
        simpa only [hσE, edist_dist] using hh
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp hh' |>.le
  have hcover : K ⊆ ⋃ x ∈ s, ball x (1 / 64) := by
    intro y hy
    obtain ⟨x, hx, hdist⟩ := hscover hy
    have hd : dist y x ≤ 1 / 128 := by
      change edist y x ≤ (σ : ℝ≥0∞) at hdist
      rw [hσE, edist_dist] at hdist
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hdist
    exact mem_iUnion₂.mpr ⟨x, hx, show dist y x < 1 / 64 by linarith⟩
  have hball (x : X) (hx : x ∈ s) : μ (ball x (1 / 64)) ≤ ENNReal.ofReal B := by
    have hxC : x ∈ N.centers := (hsK hx).1
    have hb : ball x (2 * (1 / 64 : ℝ)) ⊆ ball p 2 := by
      intro y hy
      have hyx : dist y x < 2 * (1 / 64 : ℝ) := hy
      have hxp : dist x p ≤ 31 / 16 := (hsK hx).2
      have ht := dist_triangle y x p
      change dist y p < 2
      linarith
    have hu := (h.2 ⟨x, hxC⟩ ⟨(1 : ℝ) / 64, by norm_num⟩ (by norm_num : (0 : ℝ) < 1 / 64)
      (show (N.radius ⟨x, hxC⟩ : ℝ) ≤ 1 / 64 by
        linarith [hsmall ⟨x, hxC⟩]) (by norm_num : (1 / 64 : ℝ) ≤ 1) hb).2
    apply hu.trans
    apply ENNReal.ofReal_le_ofReal
    change B * (1 / 64 : ℝ) ^ k ≤ B
    have hp : (1 / 64 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp h.1.le
  calc
    μ (ball p (31 / 16)) = μ (ball p (31 / 16) ∩ N.centers) :=
      (measure_inter_conull N.packingMeasure_compl_centers).symm
    _ ≤ μ K := measure_mono (fun _ hx => ⟨hx.2, ball_subset_closedBall hx.1⟩)
    _ ≤ μ (⋃ x ∈ s, ball x (1 / 64)) := measure_mono hcover
    _ ≤ ∑ x ∈ s, μ (ball x (1 / 64)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ s, ENNReal.ofReal B := Finset.sum_le_sum hball
    _ = (s.card : ℝ≥0∞) * ENNReal.ofReal B := by simp
    _ ≤ (D : ℝ≥0∞) ^ 2 * ENNReal.ofReal B := mul_le_mul' hcard le_rfl
    _ = ENNReal.ofReal ((D : ℝ) ^ 2 * B) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow D.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]

end CheegerJiangNaber
