/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Subsolution.PositivePower
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Positive regularization and damping of actual subsolutions -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem laplacian_scaled_regularization
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (c ε : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun y => c * (ε + u y)) x =
      c * laplacian (LeviCivita g) g u x := by
  have hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => ε + u y) := contMDiff_const.add hu
  have hgu : MDiffAt (T% fun y : M => gradientFun g u y) x :=
    (gradG g ⟨u, hu⟩).mdifferentiable x
  have hgv : MDiffAt (T% fun y : M => gradientFun g (fun z => ε + u z) y) x :=
    (gradG g ⟨fun y => ε + u y, hv⟩).mdifferentiable x
  change laplacian (LeviCivita g) g (c • (fun y => ε + u y)) x = _
  rw [laplacian_const_smul (LeviCivita g) g c (hv.mdifferentiable (by simp)) hgv,
    laplacian_add_const (LeviCivita g) g ε
      (Filter.Eventually.of_forall (hu.mdifferentiable (by simp))) hgu]

/-- Adding a positive constant and applying the prescribed exponential weight
turns `u_t <= Delta u + Q u` into a positive subsolution with damping `theta`.
The supplied derivative is the actual time derivative, and the Laplacian is
that of the actual metric at the selected time. -/
theorem positive_regularization_damped_subsolution
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {t a Q θ ε du : ℝ} {x : M}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hd : HasDerivAt (fun r => u r x) du t)
    (hu0 : 0 ≤ u t x) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hheat : du ≤ laplacian (LeviCivita g) g (u t) x + Q * u t x) :
    HasDerivAt (fun r => Real.exp (-(Q + θ) * (r - a)) * (ε + u r x))
      (Real.exp (-(Q + θ) * (t - a)) * (du - (Q + θ) * (ε + u t x))) t ∧
    0 < Real.exp (-(Q + θ) * (t - a)) * (ε + u t x) ∧
    Real.exp (-(Q + θ) * (t - a)) * (du - (Q + θ) * (ε + u t x)) ≤
      laplacian (LeviCivita g) g
        (fun y => Real.exp (-(Q + θ) * (t - a)) * (ε + u t y)) x -
      θ * (Real.exp (-(Q + θ) * (t - a)) * (ε + u t x)) := by
  have he := (((hasDerivAt_id t).sub_const a).const_mul (-(Q + θ))).exp
  simp only [id_eq, mul_one] at he
  refine ⟨?_, mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hε hu0), ?_⟩
  · convert he.mul (hd.const_add ε) using 1
    ring
  · rw [laplacian_scaled_regularization g hu]
    have hh : du - (Q + θ) * (ε + u t x) ≤
        laplacian (LeviCivita g) g (u t) x - θ * (ε + u t x) := by
      nlinarith only [hheat, mul_nonneg hQ hε.le]
    have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(Q + θ) * (t - a))).le
    nlinarith only [hm]

end RicciFlow.Analysis.Parabolic
