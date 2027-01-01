/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineLevi

/-! # The physical volume and the real Gram determinant -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- G is the real Gram determinant. The positive constant C
accounts for the fixed volume convention in the chart. -/
def nativeDiscVolumeSpeedContract : Prop :=
  ∀ G R C v : ℝ, 0 < G → 0 < R → 0 < C →
    v = 2 * Real.log (C * Real.sqrt G / R) →
    v = Real.log G - 2 * Real.log R + 2 * Real.log C ∧
    ∀ H : ℝ, 0 < H →
      G / H = Real.exp v * (R / (C * Real.sqrt H)) ^ 2

/-- A factor two multiplies the physical logarithm, not the
logarithm of the real determinant. Keep the same coefficient
when computing the ratio for an arbitrary reference metric. -/
theorem native_disc_volume_speed : nativeDiscVolumeSpeedContract := by
  intro G R C v hg hr hc hv
  constructor
  · rw [hv, Real.log_div (by positivity) hr.ne',
      Real.log_mul hc.ne' (Real.sqrt_pos.mpr hg).ne', Real.log_sqrt hg.le]
    ring
  · intro H hh
    have h : Real.exp v = (C * Real.sqrt G / R) ^ 2 := by
      rw [hv, two_mul, Real.exp_add, Real.exp_log (by positivity), sq]
    rw [h, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hg.le, Real.sq_sqrt hh.le]
    field_simp

end DifferentialGeometry.PDE.RicciFlow
end
