/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialSmooth
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # The actual Lie-group exponential is a local diffeomorphism at zero -/

noncomputable section
open Function Manifold DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

set_option backward.isDefEq.respectTransparency false in
/-- The actual differential of the Lie-group exponential at zero is the identity. -/
theorem mfderiv_exp_zero :
    mfderiv 𝓘(ℝ, E) I (fun v : E => exp (I := I) (G := G) v) 0 =
      ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  change E at v
  change (mfderiv 𝓘(ℝ, E) I (fun w : E => exp (I := I) (G := G) w) 0) v = v
  have hd := (contMDiff_exp (I := I) (G := G)).mdifferentiableAt
    (x := (0 : E)) (by simp) |>.hasMFDerivAt
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => t • v) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    simpa only [id_eq, one_smul, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt.hasMFDerivAt
  have hd' : HasMFDerivAt 𝓘(ℝ, E) I (fun w : E => exp (I := I) (G := G) w)
      ((fun t : ℝ => t • v) 0)
      (mfderiv 𝓘(ℝ, E) I (fun w : E => exp (I := I) (G := G) w) 0) := by
    have hzero : (fun t : ℝ => t • v) 0 = (0 : E) := zero_smul ℝ v
    rw [hzero]
    exact hd
  have hc := hd'.comp 0 hl
  have heq : (fun w : E => exp (I := I) (G := G) w) ∘ (fun t : ℝ => t • v) =
      oneParameterCurve (I := I) (G := G) v := funext fun t => exp_smul v t
  rw [heq] at hc
  have he := hc.mfderiv.symm.trans (hasMFDerivAt_oneParameterCurve_zero v).mfderiv
  have h := congrArg (fun T => T (1 : ℝ)) he
  change (mfderiv 𝓘(ℝ, E) I (fun w : E => exp (I := I) (G := G) w) 0)
    ((1 : ℝ) • v) = (1 : ℝ) • v at h
  simpa only [one_smul] using h

/-- The exponential has a smooth inverse on suitable neighborhoods of zero and
the group identity. -/
theorem isLocalDiffeomorphAt_exp_zero :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun v : E => exp (I := I) (G := G) v) 0 := by
  apply isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (fun v : E => exp (I := I) (G := G) v)
    (contMDiff_exp.contMDiffOn (s := Set.univ)) isOpen_univ 0 (Set.mem_univ _)
    (ContinuousLinearEquiv.refl ℝ E)
  have h := (contMDiff_exp (I := I) (G := G)).mdifferentiableAt
    (x := (0 : E)) (by simp) |>.hasMFDerivAt
  rwa [mfderiv_exp_zero] at h

end LieGroup
