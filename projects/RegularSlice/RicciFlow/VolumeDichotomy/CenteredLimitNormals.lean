/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.LocalSignCanonical

/-! # Actual unit normals from centered gradient convergence -/
noncomputable section
open Bundle Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive spatial affine changes preserve the actual oriented unit normal,
including the zero-gradient convention away from regular levels. -/
theorem centeredLimit_potentialUnitNormal_affine
    (G : SmoothRiemannianMetric I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {a : ℝ} (ha : 0 < a) (b : ℝ) (x : M) :
    potentialUnitNormal G (fun y => a*u y+b) x = potentialUnitNormal G u x := by
  have hmul : MDifferentiableAt I 𝓘(ℝ) (fun y => a*u y) x :=
    mdifferentiableAt_const.mul (hu.mdifferentiableAt (by simp))
  have hg : gradientFun G (fun y => a*u y+b) x = a • gradientFun G u x := by
    rw [gradientFun_add G hmul mdifferentiableAt_const, gradientFun_const, add_zero]
    exact gradientFun_const_smul G a (hu.mdifferentiableAt (by simp))
  simp only [gradient_eq_gradFun] at hg
  have hn : normGradSqFun G (fun y => a*u y+b) x = a^2 * normGradSqFun G u x := by
    simp only [normGradSqFun_def]
    rw [hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  unfold potentialUnitNormal
  rw [hn, hg,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, abs_of_pos ha, smul_smul]
  congr 1
  simp [mul_inv_rev, ha.ne']

/-- Convergence of actual gradients and their actual length to one yields both
normal convergence and eventual exact unit length. -/
theorem centeredLimit_potentialUnitNormal_tendsto
    {α : Type*} {l : Filter α} (G : α → SmoothRiemannianMetric I M)
    (u : α → M → ℝ) (x : M) (V : TangentSpace I x)
    (hgrad : Tendsto (fun i => gradFun (G i) (u i) x) l (𝓝 V))
    (hnorm : Tendsto (fun i => normGradSqFun (G i) (u i) x) l (𝓝 1)) :
    Tendsto (fun i => potentialUnitNormal (G i) (u i) x) l (𝓝 V) ∧
      ∀ᶠ i in l, (G i).inner x (potentialUnitNormal (G i) (u i) x)
        (potentialUnitNormal (G i) (u i) x) = 1 := by
  have hsqrt : Tendsto (fun i => Real.sqrt (normGradSqFun (G i) (u i) x)) l (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  constructor
  · simpa only [potentialUnitNormal, inv_one, one_smul] using
      (hsqrt.inv₀ one_ne_zero).smul hgrad
  · filter_upwards [hnorm.eventually (lt_mem_nhds zero_lt_one)] with i hi
    exact potentialUnitNormal_unit (G i) (u i) x hi

end RicciFlow.VolumeDichotomy
