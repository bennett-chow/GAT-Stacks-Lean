/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanStrip
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Exact hyperplane area and one-sided tube containment -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- Isometric insertion into the coordinate-zero hyperplane. -/
def euclideanZeroHead {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons 0 v.ofLp)

/-- Orthogonal decomposition of the actual Euclidean norm. -/
theorem norm_sq_euclideanHeadTailL2 {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(euclideanHeadTailL2 x).2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, euclideanHeadTailL2]

/-- Dropping the first coordinate is nonexpanding for the actual Euclidean distance. -/
theorem dist_euclidean_tail_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dist (euclideanHeadTailL2 x).2 (euclideanHeadTailL2 y).2 ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hh := norm_sq_euclideanHeadTailL2 (x - y)
  have he : (euclideanHeadTailL2 (x - y)).2 =
      (euclideanHeadTailL2 x).2 - (euclideanHeadTailL2 y).2 := rfl
  rw [he] at hh
  nlinarith [sq_nonneg ((x - y) 0)]

/-- Coordinate-zero insertion preserves the actual Euclidean norm. -/
theorem norm_euclideanZeroHead {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanZeroHead v‖ = ‖v‖ := by
  have hh := norm_sq_euclideanHeadTailL2 (euclideanZeroHead v)
  have hz : euclideanZeroHead v 0 = 0 := rfl
  have ht : (euclideanHeadTailL2 (euclideanZeroHead v)).2 = v := rfl
  rw [hz, ht, zero_pow (by decide : 2 ≠ 0), zero_add] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

/-- Coordinate-zero insertion is an isometry. -/
theorem isometry_euclideanZeroHead {n : ℕ} : Isometry (euclideanZeroHead (n := n)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have he : euclideanZeroHead x - euclideanZeroHead y = euclideanZeroHead (x - y) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [euclideanZeroHead]
  rw [he, norm_euclideanZeroHead]

/-- The base of a compact coordinate-hyperplane piece has exactly its actual
normalized Hausdorff area. -/
theorem volume_tail_image_eq_hyperplane_area {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : ∀ x ∈ A, x 0 = 0) :
    volume ((fun x => (euclideanHeadTailL2 x).2) '' A) =
      Measure.euclideanHausdorffMeasure n A := by
  have he : euclideanZeroHead '' ((fun x => (euclideanHeadTailL2 x).2) '' A) = A := by
    have hid (x) (hx : x ∈ A) : euclideanZeroHead (euclideanHeadTailL2 x).2 = x := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (hA x hx).symm
      · rfl
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [hid z hz] using hz
    · intro hx
      exact ⟨(euclideanHeadTailL2 x).2, ⟨x, hx, rfl⟩, hid x hx⟩
  have hh := isometry_euclideanZeroHead.euclideanHausdorffMeasure_image
    ((fun x => (euclideanHeadTailL2 x).2) '' A) (d := n)
  rw [he, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hh
  exact hh.symm

/-- The positive side of a thin neighborhood of a hyperplane piece lies in
the corresponding strip over the thickened base. -/
theorem positive_tube_subset_strip {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : ∀ x ∈ A, x 0 = 0) (ε : ℝ) :
    {x | 0 ≤ x 0} ∩ Metric.thickening ε A ⊆
      euclideanHeadTailL2 ⁻¹' (Icc 0 ε ×ˢ
        Metric.cthickening ε ((fun x => (euclideanHeadTailL2 x).2) '' A)) := by
  intro x hx
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hx.2
  have hc : |x 0| ≤ dist x z := by
    have hh := PiLp.norm_apply_le (x - z) 0
    simpa only [PiLp.sub_apply, hA z hz, sub_zero, Real.norm_eq_abs, dist_eq_norm] using hh
  refine ⟨⟨hx.1, (le_abs_self _).trans (hc.trans hd.le)⟩, ?_⟩
  apply Metric.thickening_subset_cthickening
  exact Metric.mem_thickening_iff.mpr
    ⟨(euclideanHeadTailL2 z).2, ⟨z, hz, rfl⟩, (dist_euclidean_tail_le x z).trans_lt hd⟩

/-- The normalized one-sided tube around a compact hyperplane piece has
arbitrarily small excess over its actual Hausdorff area. No differentiability
or regularity is assumed of the compact base. -/
theorem eventually_positive_tube_volume_div_le {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : IsCompact A)
    (hplane : ∀ x ∈ A, x 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      volume ({x | 0 ≤ x 0} ∩ Metric.thickening ε A) / ENNReal.ofReal ε ≤
        Measure.euclideanHausdorffMeasure n A + ENNReal.ofReal η := by
  have htail : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (euclideanHeadTailL2 x).2) :=
    (show LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
      (euclideanHeadTailL2 x).2) from LipschitzWith.of_dist_le_mul
        (by simpa using dist_euclidean_tail_le (n := n))).continuous
  have hB := hA.image htail
  have hlim := tendsto_normalized_euclidean_strip hB
  rw [volume_tail_image_eq_hyperplane_area hplane] at hlim
  have hfinite : Measure.euclideanHausdorffMeasure n A ≠ ⊤ := by
    rw [← volume_tail_image_eq_hyperplane_area hplane]
    exact hB.measure_lt_top.ne
  have hlt : Measure.euclideanHausdorffMeasure n A <
      Measure.euclideanHausdorffMeasure n A + ENNReal.ofReal η :=
    ENNReal.lt_add_right hfinite (ENNReal.ofReal_ne_zero_iff.mpr hη)
  filter_upwards [hlim.eventually (Iio_mem_nhds hlt)] with ε hε
  exact (ENNReal.div_le_div_right
    (measure_mono (positive_tube_subset_strip hplane ε)) _).trans hε.le

end RicciFlow.Analysis.Integration.Measure
