/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Ordinary curvature-radius lower bounds under genuine parabolic scaling

This bridge is independent of either splitting regularity branch. It uses
exact native radius scaling and retains infinite radii and the original carrier.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A literal normalized unit-radius bound is exactly the corresponding
physical lower bound. No regularity or entropy assertion is supplied by scaling. -/
theorem closedPast_curvatureRadius_normalized_lower_iff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T r c : ℝ} (hT : T ∈ D.carrier) (hr : 0 < r) (p : M) :
    ENNReal.ofReal c ≤ curvatureRadius
      (parabolicSolution S T ((r^2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hr)) hT) p 0 ↔
      ENNReal.ofReal (c*r) ≤ curvatureRadius S p T := by
  have hs : Real.sqrt ((r^2)⁻¹) = r⁻¹ := by
    rw [Real.sqrt_inv,Real.sqrt_sq hr.le]
  rw [curvatureRadius_parabolicSolution,parabolicTime_zero,hs]
  have hcancel : ENNReal.ofReal r * ENNReal.ofReal (r⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one]
  constructor
  · intro h
    have hm := mul_le_mul_right h (ENNReal.ofReal r)
    rw [← mul_assoc,hcancel,one_mul,← ENNReal.ofReal_mul hr.le,mul_comm r c] at hm
    exact hm
  · intro h
    have hm := mul_le_mul_right h (ENNReal.ofReal (r⁻¹))
    have he : ENNReal.ofReal (r⁻¹) * ENNReal.ofReal (c*r) = ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
      congr 1
      field_simp [hr.ne']
    rw [he] at hm
    exact hm

end RicciFlow.VolumeDichotomy
