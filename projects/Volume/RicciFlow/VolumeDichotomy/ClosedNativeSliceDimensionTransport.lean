/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCommonNativeTrajectoryLaw

/-! # A dimension-index transport preserves the literal original slice point -/
noncomputable section
open Set DifferentialGeometry Bamler Bamler.MetricFlow
universe u
namespace RicciFlow.VolumeDichotomy

/-- Only the proved dimension index changes; the original native point does not. -/
def nativeSliceDimensionCast {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    {n m : ℕ} (h : n = m) (z : SliceManifold F t n) : SliceManifold F t m := h ▸ z

theorem nativeSliceDimensionCast_continuous {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    {n m : ℕ} (h : n = m) : Continuous (nativeSliceDimensionCast F t h) := by
  cases h
  exact continuous_id

@[simp] theorem nativeSliceDimensionCast_native {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    {n m : ℕ} (h : n = m) (z : SliceManifold F t n) :
    (nativeSliceDimensionCast F t h z : F.regularPart) = (z : F.regularPart) := by
  cases h
  rfl

@[simp] theorem nativeSliceDimensionCast_toSlice {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    {n m : ℕ} (h : n = m) (ht : t ∈ I) (z : SliceManifold F t n) :
    SliceManifold.toSlice ht (nativeSliceDimensionCast F t h z) = SliceManifold.toSlice ht z := by
  cases h
  rfl

end RicciFlow.VolumeDichotomy
