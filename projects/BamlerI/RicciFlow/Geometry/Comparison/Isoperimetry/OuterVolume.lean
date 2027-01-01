/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.Isoperimetric.Isoperimetric
import RicciFlow.Geometry.Comparison.Isoperimetry.ChartTransfer
import RicciFlow.Geometry.Manifold.RegularBoundaryVolume

/-!
# Sharp Euclidean outer-volume inequality in the receiving normalization

The Brunn-Minkowski producer is independent of Ricci flow. The boundary-area
limit is a separate geometric theorem; this module does not assume or assert
that an outer-volume slope already is Hausdorff boundary area.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter DifferentialGeometry
open scoped ENNReal Topology Manifold ContDiff
namespace RicciFlow.Geometry.Comparison.Isoperimetry

private theorem volume_apply_borel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m : MeasurableSpace E) (hm : @BorelSpace E _ m) (S : Set E) :
    (letI : MeasurableSpace E := m
     letI : BorelSpace E := hm
     volume S) =
    (letI : MeasurableSpace E := borel E
     letI : BorelSpace E := ⟨rfl⟩
     volume S) := by
  have he : m = borel E := hm.measurable_eq
  subst m
  rfl

/-- Native Euclidean volume and the foundation's canonical Borel Euclidean
volume agree on every set, including nonmeasurable sets. -/
theorem riemannianVolumeMeasure_euclidean_apply {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))
      (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S = volume S := by
  rw [Integral.Measure.riemannianVolumeMeasure_euclideanMetric]
  exact (volume_apply_borel (EuclideanSpace ℝ (Fin n))
    (WithLp.measurableSpace 2 ((i : Fin n) → ℝ)) inferInstance S).symm

/-- Outer thickening volume increment divided by the positive thickening radius.
All operations retain extended values. -/
def outerVolumeSlope {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : ℝ≥0∞ :=
  (volume (Metric.thickening ε S) - volume S) / ENNReal.ofReal ε

/-- The independent Brunn-Minkowski theorem in the exact natural-power
normalization of the pseudolocality isoperimetric contract. -/
theorem euclideanConstant_mul_volume_pow_le_outerVolumeSlope_pow
    {n : ℕ} (hn : 2 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    euclideanConstant n * volume S ^ (n - 1) ≤ outerVolumeSlope S ε ^ n := by
  by_cases hne : S.Nonempty
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h := RicciFlow.Analysis.Euclidean.Isoperimetric.isoperimetric_inequality
      hε hne hS hfinite
    rw [add_ball_zero] at h
    have hp := pow_le_pow_left' h (d + 1)
    have he1 : (1 - ((d : ℝ) + 1)⁻¹) * (d + 1) = (d : ℝ) := by
      field_simp
      ring
    have he2 : ((d : ℝ) + 1)⁻¹ * (d + 1) = 1 := by
      field_simp
    simp only [mul_pow, ← ENNReal.rpow_mul_natCast, Nat.cast_add, Nat.cast_one,
      he1, he2, ENNReal.rpow_one, ENNReal.rpow_natCast] at hp
    simpa only [euclideanConstant, outerVolumeSlope, Nat.cast_add, Nat.cast_one,
      Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_assoc, mul_comm, mul_left_comm] using hp
  · have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hempty, outerVolumeSlope, show n - 1 ≠ 0 by omega]

/-- A verified analytic reduction: if the actual outer-volume slope tends to
Hausdorff boundary area, the required sharp geometric inequality follows. -/
theorem isoperimetricInequality_of_outerVolumeSlope_tendsto
    {n : ℕ} (hn : 2 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    (hboundary : Tendsto (outerVolumeSlope S) (𝓝[>] (0 : ℝ))
      (𝓝 (RicciFlow.Analysis.Integration.Measure.boundaryArea
        (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S))) :
    IsoperimetricInequality (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) 0 S := by
  have hh : euclideanConstant n * volume S ^ (n - 1) ≤
      RicciFlow.Analysis.Integration.Measure.boundaryArea
        (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S ^ n := by
    apply ge_of_tendsto ((ENNReal.continuous_pow n).tendsto _ |>.comp hboundary)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact euclideanConstant_mul_volume_pow_le_outerVolumeSlope_pow hn hS hfinite hε
  simpa only [IsoperimetricInequality, sub_zero, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace_fin, riemannianVolumeMeasure_euclidean_apply] using hh

/-- Passing from a C1 domain to its compact closure preserves the exact
outer-volume slope; the added frontier has zero ambient volume. -/
theorem outerVolumeSlope_closure {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : RicciFlow.Geometry.Manifold.HasRegularBoundary
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1 S)
    (hK : IsCompact (closure S)) (ε : ℝ) :
    outerVolumeSlope (closure S) ε = outerVolumeSlope S ε := by
  unfold outerVolumeSlope
  rw [Metric.thickening_closure, hS.volume_closure_eq hK]

/-- A full outer-volume slope limit implies the exact C1 isoperimetric contract.
The public Euclidean C1 theorem uses the weaker upper-approximation criterion. -/
theorem euclideanC1Isoperimetric_of_outerVolumeSlope_tendsto
    {n : ℕ} (hn : 2 ≤ n)
    (hboundary : ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsOpen S → IsPreconnected S →
      RicciFlow.Geometry.Manifold.HasRegularBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 S →
      IsCompact (closure S) → Tendsto (outerVolumeSlope S) (𝓝[>] (0 : ℝ))
        (𝓝 (RicciFlow.Analysis.Integration.Measure.boundaryArea
          (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S))) :
    EuclideanC1Isoperimetric n := by
  intro S hS hconn hreg hK
  exact isoperimetricInequality_of_outerVolumeSlope_tendsto hn hS.measurableSet
    (lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top).ne
    (hboundary S hS hconn hreg hK)

/-- Only upper approximations of boundary area by positive outer slopes are
needed. In particular, a full Minkowski-content limit is stronger than required. -/
theorem isoperimetricInequality_of_outerVolumeSlope_upper_approximation
    {n : ℕ} (hn : 2 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hfinite : volume S ≠ ⊤)
    (hupper : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧
      outerVolumeSlope S ε ≤
        RicciFlow.Analysis.Integration.Measure.boundaryArea
          (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S + ENNReal.ofReal η) :
    IsoperimetricInequality (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) 0 S := by
  let A := RicciFlow.Analysis.Integration.Measure.boundaryArea
    (euclideanMetric (E := EuclideanSpace ℝ (Fin n))) S
  have ht : Tendsto (fun η : ℝ => (A + ENNReal.ofReal η) ^ n)
      (𝓝[>] (0 : ℝ)) (𝓝 (A ^ n)) := by
    have hh : Tendsto (fun η : ℝ => A + ENNReal.ofReal η)
        (𝓝[>] (0 : ℝ)) (𝓝 A) := by
      simpa using tendsto_const_nhds.add (ENNReal.tendsto_ofReal
        (show Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
    exact ((ENNReal.continuous_pow n).tendsto A).comp hh
  have hbound : euclideanConstant n * volume S ^ (n - 1) ≤ A ^ n := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨ε, hε, he⟩ := hupper η hη
    exact (euclideanConstant_mul_volume_pow_le_outerVolumeSlope_pow hn hS hfinite hε).trans
      (pow_le_pow_left' he n)
  simpa only [IsoperimetricInequality, sub_zero, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace_fin, riemannianVolumeMeasure_euclidean_apply] using hbound

end RicciFlow.Geometry.Comparison.Isoperimetry
