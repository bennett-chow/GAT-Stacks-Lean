/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.LocalComparison
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Local distance distortion and normalized Hausdorff measure -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- The usual Lipschitz image bound retains the exact Euclidean normalization
of Hausdorff measure, in all dimensions and for sets of infinite measure. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzOn {f : X → Y} {K : ℝ≥0}
    {s : Set X} (hf : LipschitzOnWith K f s) (d : ℕ) :
    Measure.euclideanHausdorffMeasure d (f '' s) ≤
      (K : ℝ≥0∞) ^ d * Measure.euclideanHausdorffMeasure d s := by
  have h := hf.hausdorffMeasure_image_le (show (0 : ℝ) ≤ d by positivity)
  simp only [ENNReal.rpow_natCast] at h
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_right h _).trans_eq (mul_left_comm _ _ _)

/-- A uniform local Lipschitz constant suffices for the global measure bound.
The proof uses a countable open cover and disjointification, without assuming
finite Hausdorff measure or globally Lipschitz distances. -/
theorem map_euclideanHausdorffMeasure_le_of_locally_lipschitz [LindelofSpace X]
    (e : X ≃ₜ Y) {K : ℝ≥0}
    (hlocal : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K e U)
    (d : ℕ) :
    (Measure.euclideanHausdorffMeasure d).map e.symm ≤
      (K : ℝ≥0∞) ^ d • (Measure.euclideanHausdorffMeasure d : Measure X) := by
  apply le_of_locally_restrict_le
  intro x
  obtain ⟨U, hU, hx, hL⟩ := hlocal x
  refine ⟨U, hU, hx, Measure.le_iff.mpr ?_⟩
  intro s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply e.symm.continuous.measurable (hs.inter hU.measurableSet),
    Measure.smul_apply, smul_eq_mul]
  have himage : e '' (s ∩ U) = e.symm ⁻¹' (s ∩ U) :=
    e.toEquiv.image_eq_preimage_symm (s ∩ U)
  rw [← himage]
  exact euclideanHausdorffMeasure_image_le_of_lipschitzOn
    (hL.mono inter_subset_right) d

/-- Arbitrarily small local distortion above one gives exact nonexpansion of
normalized Hausdorff measure. Infinite measure is retained in the limiting step. -/
theorem map_euclideanHausdorffMeasure_le_of_locally_almost_isometry [LindelofSpace X]
    (e : X ≃ₜ Y)
    (hlocal : ∀ K : ℝ≥0, 1 < K → ∀ x : X,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K e U)
    (d : ℕ) :
    (Measure.euclideanHausdorffMeasure d).map e.symm ≤
      (Measure.euclideanHausdorffMeasure d : Measure X) := by
  apply le_of_le_smul_pow d
  intro K hK
  exact map_euclideanHausdorffMeasure_le_of_locally_lipschitz e (hlocal K hK) d

/-- A homeomorphism with arbitrarily small local distortion in both directions
preserves normalized Hausdorff measure exactly. This applies to intrinsic and
ambient metrics once their local comparison is proved. -/
theorem measurePreserving_euclideanHausdorffMeasure_of_locally_almost_isometry
    [LindelofSpace X] [LindelofSpace Y] (e : X ≃ₜ Y)
    (he : ∀ K : ℝ≥0, 1 < K → ∀ x : X,
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith K e U)
    (hei : ∀ K : ℝ≥0, 1 < K → ∀ y : Y,
      ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ LipschitzOnWith K e.symm V)
    (d : ℕ) :
    MeasurePreserving e (Measure.euclideanHausdorffMeasure d)
      (Measure.euclideanHausdorffMeasure d) := by
  refine ⟨e.continuous.measurable, le_antisymm ?_ ?_⟩
  · exact map_euclideanHausdorffMeasure_le_of_locally_almost_isometry e.symm hei d
  · have h := Measure.map_mono
      (map_euclideanHausdorffMeasure_le_of_locally_almost_isometry e he d)
      e.continuous.measurable
    have hcomp : (e ∘ e.symm) = id := funext e.apply_symm_apply
    simpa only [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      hcomp, Measure.map_id] using h

end RicciFlow.Analysis.Integration.Measure
