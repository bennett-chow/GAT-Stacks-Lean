/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.CheegerJiangNaber.Necks.FinitePackingMass
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! S-finiteness of the actual packing measure when every radius is positive. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- Strictly positive radii remove the Hausdorff part, and actual neck-ball
separation gives countably many finite atoms. The packing measure is thus
s-finite without any global mass bound or uniform positive radius floor. -/
theorem sFinite_packingMeasure_of_positive_radii (N : NeckGeometry n k δ η p)
    (hpos : ∀ x : N.centers, 0 < N.radius x) :
    SFinite (neckPackingMeasure k N.centers N.radius) := by
  let : Countable (PositiveRadiusCenter N.centers N.radius) := N.countable_positive_centers
  rw [neckPackingMeasure, zeroRadiusCenters_eq_empty_of_pos hpos,
    Measure.restrict_empty, add_zero]
  let : ∀ x : PositiveRadiusCenter N.centers N.radius,
      IsFiniteMeasure ((N.radius x.1 : ℝ≥0∞) ^ k • Measure.dirac (x.1 : X)) :=
    fun x => (Measure.dirac (x.1 : X)).smul_finite (ENNReal.pow_ne_top (by simp))
  infer_instance

/-- The actual atomic-plus-Hausdorff packing measure gives no mass to the
complement of its center set. No positivity assumption is needed. -/
theorem packingMeasure_compl_centers (N : NeckGeometry n k δ η p) :
    neckPackingMeasure k N.centers N.radius N.centersᶜ = 0 := by
  rw [neckPackingMeasure, Measure.add_apply, Measure.sum_apply _ N.measurable_centers.compl,
    Measure.restrict_apply N.measurable_centers.compl]
  have he : N.centersᶜ ∩ zeroRadiusCenters N.centers N.radius = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, y, _hy, rfl⟩
    exact hx y.property
  rw [he, measure_empty, add_zero]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  rw [Measure.smul_apply, Measure.dirac_apply' _ N.measurable_centers.compl]
  simp only [indicator_of_notMem (show (x.1 : X) ∉ N.centersᶜ from
    not_not_intro x.1.property), smul_zero]

/-- Almost every point for the actual packing measure is a center. -/
theorem ae_mem_centers_packingMeasure (N : NeckGeometry n k δ η p) :
    ∀ᵐ x ∂neckPackingMeasure k N.centers N.radius, x ∈ N.centers := by
  rw [ae_iff]
  exact N.packingMeasure_compl_centers

end CheegerJiangNaber.NeckGeometry
