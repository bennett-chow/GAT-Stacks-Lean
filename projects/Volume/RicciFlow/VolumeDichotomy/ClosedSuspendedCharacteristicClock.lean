/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # The physical time of a maximal suspended trajectory -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A trajectory of a suspended time-dependent field has its original time on the
entire maximal interval, including when that interval has a finite endpoint. -/
theorem maximal_suspended_characteristic_time
    (Z : (p : ℝ × M) → TangentSpace (𝓘(ℝ).prod I) p)
    (smooth : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1
      (fun p => (⟨p, Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))))
    (clock : ∀ p, (Z p).1 = 1) (p : ℝ × M) {u : ℝ}
    (hu : u ∈ maximalIntegralCurveInterval Z p) :
    (maximalIntegralCurve Z p u).1 = p.1 + u := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let γ := maximalIntegralCurve Z p
  let J := maximalIntegralCurveInterval Z p
  have zero : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (smooth p)
  have sol : IsMIntegralCurveOn γ Z J := isMIntegralCurveOn_maximalIntegralCurve smooth
  have deriv (r : ℝ) (hr : r ∈ J) : HasDerivAt (fun s => (γ s).1-s) 0 r := by
    have md := (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := I) (γ r)).comp r
      ((sol r hr).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds hr))
    have h : HasDerivAt (fun s => (γ s).1) 1 r := by
      rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
      apply md.congr_mfderiv
      apply ContinuousLinearMap.ext
      intro z
      change (show ℝ from z) * (Z (γ r)).1 = (show ℝ from z) * 1
      rw [clock]
    simpa only [sub_self,id_eq] using h.fun_sub (hasDerivAt_id r)
  have fixed := isOpen_maximalIntegralCurveInterval.is_const_of_deriv_eq_zero
    isPreconnected_maximalIntegralCurveInterval
    (fun r hr => (deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (deriv r hr).deriv) hu zero
  simpa only [γ,maximalIntegralCurve_zero zero,sub_zero,sub_eq_iff_eq_add] using fixed

end RicciFlow.VolumeDichotomy
