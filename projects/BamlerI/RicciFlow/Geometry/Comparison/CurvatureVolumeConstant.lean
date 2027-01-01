/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeInjectivity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # A positive dimensional injectivity constant

Finiteness and positivity are established in ENNReal before passing to real
numbers. The definition contains only dimension and the initial volume bound.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ENNReal
namespace RicciFlow.Geometry.Comparison

/-- The Euclidean unit sphere measure in dimension n. -/
def unitSphereMeasure (n : ℕ) : ℝ≥0∞ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ

theorem unitSphereMeasure_pos {n : ℕ} (hn : 0 < n) : 0 < unitSphereMeasure n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [unitSphereMeasure, Measure.toSphere_apply_univ]
  exact ENNReal.mul_pos_iff.mpr ⟨by simpa using hn,
    Metric.measure_ball_pos volume _ zero_lt_one⟩

theorem unitSphereMeasure_ne_top (n : ℕ) : unitSphereMeasure n ≠ ⊤ := by
  rw [unitSphereMeasure, Measure.toSphere_apply_univ]
  exact ENNReal.mul_ne_top (by simp) (measure_ball_lt_top (μ := volume)).ne

theorem unitSphereMeasure_eq_model
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure E).toSphere univ = unitSphereMeasure (Module.finrank ℝ E) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (R := ℝ) (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  rw [unitSphereMeasure, Measure.toSphere_apply_univ, Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball, InnerProductSpace.volume_ball]
  simp only [finrank_euclideanSpace, Fintype.card_fin]

/-- The explicit finite denominator from local volume comparison. -/
def curvatureVolumeDenominator (n : ℕ) : ℝ≥0∞ :=
  unitSphereMeasure n * ENNReal.ofReal
      (hyperbolicRadialVolume 1 (n - 1) (curvatureVolumeRadius n / 8)) +
    unitSphereMeasure n * ENNReal.ofReal
      (hyperbolicRadialVolume 1 (n - 1) (curvatureVolumeRadius n / 4))

theorem curvatureVolumeDenominator_pos {n : ℕ} (hn : 0 < n) :
    0 < curvatureVolumeDenominator n := by
  have hR := (curvatureVolumeRadius_bounds n).1
  have hfirst : 0 < unitSphereMeasure n * ENNReal.ofReal
      (hyperbolicRadialVolume 1 (n - 1) (curvatureVolumeRadius n / 8)) :=
    ENNReal.mul_pos_iff.mpr ⟨unitSphereMeasure_pos hn,
      ENNReal.ofReal_pos.mpr (hyperbolicRadialVolume_pos zero_le_one (by positivity))⟩
  exact hfirst.trans_le (le_add_right le_rfl)

theorem curvatureVolumeDenominator_ne_top (n : ℕ) :
    curvatureVolumeDenominator n ≠ ⊤ := by
  exact ENNReal.add_ne_top.mpr ⟨
    ENNReal.mul_ne_top (unitSphereMeasure_ne_top n) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (unitSphereMeasure_ne_top n) ENNReal.ofReal_ne_top⟩

/-- Extended-measure form of the universal injectivity lower bound. -/
def curvatureVolumeInjectivityENN (n : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (curvatureVolumeRadius n / 16) *
    (ENNReal.ofReal (Real.exp (-((n - 1 : ℕ) : ℝ)) *
      (curvatureVolumeRadius n / 16) ^ n) * ENNReal.ofReal v) /
    curvatureVolumeDenominator n

theorem curvatureVolumeInjectivityENN_pos {n : ℕ}
    {v : ℝ} (hv : 0 < v) : 0 < curvatureVolumeInjectivityENN n v := by
  have hR := (curvatureVolumeRadius_bounds n).1
  apply ENNReal.div_pos _ (curvatureVolumeDenominator_ne_top n)
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ENNReal.ofReal_pos.mpr hv).ne')

theorem curvatureVolumeInjectivityENN_ne_top {n : ℕ} (hn : 0 < n) (v : ℝ) :
    curvatureVolumeInjectivityENN n v ≠ ⊤ := by
  exact ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    (curvatureVolumeDenominator_pos hn).ne'

/-- A real positive constant chosen before any manifold. -/
def curvatureVolumeInjectivityConstant (n : ℕ) (v : ℝ) : ℝ :=
  (curvatureVolumeInjectivityENN n v).toReal

theorem curvatureVolumeInjectivityConstant_pos {n : ℕ} (hn : 0 < n)
    {v : ℝ} (hv : 0 < v) : 0 < curvatureVolumeInjectivityConstant n v :=
  ENNReal.toReal_pos (curvatureVolumeInjectivityENN_pos hv).ne'
    (curvatureVolumeInjectivityENN_ne_top hn v)

theorem ofReal_curvatureVolumeInjectivityConstant {n : ℕ} (hn : 0 < n) (v : ℝ) :
    ENNReal.ofReal (curvatureVolumeInjectivityConstant n v) =
      curvatureVolumeInjectivityENN n v :=
  ENNReal.ofReal_toReal (curvatureVolumeInjectivityENN_ne_top hn v)

end RicciFlow.Geometry.Comparison
