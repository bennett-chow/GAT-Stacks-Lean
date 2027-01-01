/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanHyperplaneTube
import RicciFlow.Analysis.Integration.Measure.HyperplaneCoordinates

/-! # Sharp one-sided tube control in any Euclidean hyperplane -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- The area coefficient for a one-sided tube is one in every orientation,
with the actual Euclidean norm and normalized Hausdorff measure. -/
theorem eventually_linear_positive_tube_volume_div_le {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) (hL : L ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : IsCompact A)
    (hplane : ∀ x ∈ A, L x = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      volume ({x | 0 ≤ L x} ∩ Metric.thickening ε A) / ENNReal.ofReal ε ≤
        Measure.euclideanHausdorffMeasure n A + ENNReal.ofReal η := by
  obtain ⟨Q, hQ⟩ := exists_orthogonal_coordinates_for_functional L hL
  have hn : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hQA : ∀ x ∈ Q '' A, x 0 = 0 := by
    rintro x ⟨y, hy, rfl⟩
    have hh := hplane y hy
    rw [hQ] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn.ne'
  have hevent := eventually_positive_tube_volume_div_le (hA.image Q.continuous) hQA hη
  rw [Q.isometry.euclideanHausdorffMeasure_image] at hevent
  filter_upwards [hevent] with ε hε
  apply le_trans _ hε
  apply ENNReal.div_le_div_right
  have hv (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) : volume (Q '' B) = volume B := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      Q.isometry.euclideanHausdorffMeasure_image B (d := n + 1)
  rw [← hv ({x | 0 ≤ L x} ∩ Metric.thickening ε A)]
  apply measure_mono
  rintro x ⟨y, hy, rfl⟩
  refine ⟨(mul_nonneg_iff_of_pos_left hn).mp (by rw [← hQ]; exact hy.1), ?_⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.mp hy.2
  exact Metric.mem_thickening_iff.mpr ⟨Q z, ⟨z, hz, rfl⟩, by simpa using hd⟩

end RicciFlow.Analysis.Integration.Measure
