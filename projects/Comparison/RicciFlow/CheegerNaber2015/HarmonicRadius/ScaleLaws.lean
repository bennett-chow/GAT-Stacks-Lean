/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Similarity
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Harmonic radius under homothety and recentering

Coordinate translations control the loss of radius using distance in the
coordinate ball. Consequently harmonic radius is lower semicontinuous in
the manifold topology and attains its minimum on nonempty compact sets.
-/

noncomputable section
open Set Manifold
open scoped ENNReal Manifold ContDiff Topology
namespace DifferentialGeometry
open HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

private theorem unit_scaled_metric (g : SmoothRiemannianMetric (𝓡 n) M) :
    scaleMetric (1⁻¹ ^ 2) (by norm_num) g = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp [scaleMetric_inner]

/-- Exact radius loss under translation by a vector in the coordinate chart. -/
theorem HarmonicRadius.IsChart.hasChart_translate {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : M} {r s : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
    (h : IsChart g x r φ) (b : Coordinates n) (hs : 0 < s) (hbr : s + ‖b‖ ≤ r) :
    HasChart g (φ b) s := by
  have hr : s * 1 ≤ r := by linarith [norm_nonneg b]
  rw [← unit_scaled_metric g]
  apply h.hasChart_similarity 1 zero_lt_one b hs hr
  intro z hz
  simp only [mem_ball_zero_iff, one_smul] at hz ⊢
  exact (norm_add_le z b).trans_lt (by linarith)

/-- Dilation by a multiplies the radius of every individual harmonic chart. -/
theorem HarmonicRadius.HasChart.scaleMetric {g : SmoothRiemannianMetric (𝓡 n) M}
    {x : M} {r : ℝ} (h : HasChart g x r) (a : ℝ) (ha : 0 < a) :
    HasChart (DifferentialGeometry.scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x (a * r) := by
  obtain ⟨φ, h⟩ := h
  have hp := inv_pos.mpr ha
  have he : a * r * a⁻¹ = r := by field_simp
  have hd := h.hasChart_similarity a⁻¹ hp 0 (mul_pos ha h.radius_pos) he.le (by
    intro z hz
    simp only [mem_ball_zero_iff, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hz ⊢
    calc
      a⁻¹ * ‖z‖ < a⁻¹ * (a * r) := mul_lt_mul_of_pos_left hz hp
      _ = r := by field_simp)
  simpa only [inv_inv, h.center] using hd

/-- Harmonic radius is exactly homogeneous, including the values zero and infinity. -/
theorem harmonicRadius_scaleMetric (g : SmoothRiemannianMetric (𝓡 n) M)
    (a : ℝ) (ha : 0 < a) (x : M) :
    harmonicRadius (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x =
      ENNReal.ofReal a * harmonicRadius g x := by
  let G := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  have hcancel : scaleMetric (a⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [G, scaleMetric_inner]
    field_simp
  apply le_antisymm
  · apply iSup_le
    intro s
    have h := s.property.scaleMetric a⁻¹ (inv_pos.mpr ha)
    change HasChart (scaleMetric (a⁻¹ ^ 2) _ G) x (a⁻¹ * s.val) at h
    rw [hcancel] at h
    calc
      _ = ENNReal.ofReal a * ENNReal.ofReal (a⁻¹ * s.val) := by
        rw [← ENNReal.ofReal_mul ha.le, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h.le_harmonicRadius
  · change ENNReal.ofReal a * (⨆ r : {s : ℝ // HasChart g x s}, ENNReal.ofReal r.val) ≤ _
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro s
    rw [← ENNReal.ofReal_mul ha.le]
    exact (s.property.scaleMetric a ha).le_harmonicRadius

/-- Lower semicontinuity on a fixed smooth manifold follows from translated
charts alone, including where the harmonic radius is infinite. -/
theorem lowerSemicontinuous_harmonicRadius (g : SmoothRiemannianMetric (𝓡 n) M) :
    LowerSemicontinuous (harmonicRadius g) := by
  intro x t ht
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp ht
  obtain ⟨φ, hφ⟩ := r.property
  obtain ⟨s, _, hts, hsr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  have hs : 0 < s := ENNReal.ofReal_pos.mp (bot_le.trans_lt hts)
  have hsr' : s < r.val := (ENNReal.ofReal_lt_ofReal_iff hφ.radius_pos).mp hsr
  let W := Metric.ball (0 : Coordinates n) (r.val - s)
  have hW : W ⊆ φ.source := (Metric.ball_subset_ball (sub_le_self _ hs.le)).trans hφ.source_subset
  have hWO := φ.isOpen_image_of_subset_source Metric.isOpen_ball hW
  have hx : x ∈ φ '' W := ⟨0, Metric.mem_ball_self (sub_pos.mpr hsr'), hφ.center⟩
  filter_upwards [hWO.mem_nhds hx] with y hy
  obtain ⟨b, hb, rfl⟩ := hy
  have hbn : ‖b‖ < r.val - s := mem_ball_zero_iff.mp hb
  exact hts.trans_le (hφ.hasChart_translate b hs (by linarith)).le_harmonicRadius

/-- In particular, the minimizing fiber point exists for compact fibers in §5.2. -/
theorem exists_isMinOn_harmonicRadius_of_isCompact (g : SmoothRiemannianMetric (𝓡 n) M)
    {K : Set M} (hne : K.Nonempty) (hK : IsCompact K) :
    ∃ x ∈ K, IsMinOn (harmonicRadius g) K x :=
  ((lowerSemicontinuous_harmonicRadius g).lowerSemicontinuousOn K).exists_isMinOn hne hK

end DifferentialGeometry
