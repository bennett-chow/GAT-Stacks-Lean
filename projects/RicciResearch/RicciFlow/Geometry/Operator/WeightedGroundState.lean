/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian

/-! Pointwise ground-state conjugation for the nonnegative weighted Laplacian. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The positive square root of the density `exp (-f)`. -/
def weightedGroundState (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => Real.exp (-f x / 2),
    Real.contDiff_exp.contMDiff.comp (f.contMDiff.neg.div_const 2)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The reciprocal is obtained by reversing the sign of the weight potential. -/
theorem weightedGroundState_mul_neg (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    weightedGroundState f x * weightedGroundState (-f) x = 1 := by
  change Real.exp (-f x / 2) * Real.exp (-(-f x) / 2) = 1
  rw [← Real.exp_add, show -f x / 2 + -(-f x) / 2 = 0 by ring, Real.exp_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Squaring the ground state recovers the original density. -/
theorem weightedGroundState_sq (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    weightedGroundState f x * weightedGroundState f x = Real.exp (-f x) := by
  change Real.exp (-f x / 2) * Real.exp (-f x / 2) = Real.exp (-f x)
  rw [← Real.exp_add, show -f x / 2 + -f x / 2 = -f x by ring]

private theorem gradFun_weightedGroundState (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    gradFun g (weightedGroundState f) x =
      (-(weightedGroundState f x) / 2) • gradFun g f x := by
  have hf := f.contMDiff.mdifferentiable (by simp) x
  have heq : (fun y => -f y / 2) = (-1 / 2 : ℝ) • (f : M → ℝ) := by
    funext y
    change -f y / 2 = (-1 / 2 : ℝ) * f y
    ring
  change gradFun g (fun y => Real.exp (-f y / 2)) x = _
  rw [gradFun_comp g Real.differentiable_exp.differentiableAt
    ((f.contMDiff.neg.div_const 2).mdifferentiable (by simp) x), Real.deriv_exp]
  rw [heq, gradFun_const_smul g _ hf, smul_smul]
  congr 1
  change Real.exp (-f x / 2) * (-1 / 2) = -Real.exp (-f x / 2) / 2
  ring

variable [I.Boundaryless] [T2Space M]

/-- Multiplication by `exp (-f/2)` conjugates `L_f = -Δ_f` to the ordinary
negative Laplacian with potential `Δa/a`, where `a = exp (-f/2)`. -/
theorem positiveWeightedLaplacian_groundState (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (x : M) :
    weightedGroundState f x * positiveWeightedLaplacian g f u x =
      -ΔG g (weightedGroundState f * u) x + ΔG g (weightedGroundState f) x * u x := by
  have hprod := weightedLaplacian_mul g (0 : C^∞⟮I, M; ℝ⟯) (weightedGroundState f) u x
  simp only [weightedLaplacian_apply] at hprod
  have hzero : gradFun g (0 : C^∞⟮I, M; ℝ⟯) x = 0 := gradFun_const g 0 x
  simp only [hzero, map_zero, zero_apply, sub_zero, gradFun_weightedGroundState,
    map_smul, smul_apply, smul_eq_mul] at hprod
  simp only [positiveWeightedLaplacian, weightedLaplacian_apply]
  rw [hprod]
  ring

end RicciFlow.Geometry.Operator
