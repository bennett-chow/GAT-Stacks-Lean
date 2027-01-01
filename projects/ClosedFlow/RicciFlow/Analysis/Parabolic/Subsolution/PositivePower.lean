/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive real powers preserve the actual subsolution inequality -/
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

/-- For every real exponent at least one, the actual Laplacian chain rule
retains a nonnegative gradient term. The zeroth-order coefficient is multiplied
by exactly the exponent; no dimension or curvature bound is involved. -/
theorem rpow_laplacian_subsolution_bound
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {p a Q : ℝ} (hp : 1 ≤ p) {x : M}
    (ha : a ≤ laplacian (LeviCivita g) g u x + Q * u x) :
    p * u x ^ (p - 1) * a ≤ laplacian (LeviCivita g) g (fun y => u y ^ p) x +
      p * Q * u x ^ p := by
  have hgrad : MDiffAt (T% fun y : M => gradientFun g u y) x :=
    (gradG g ⟨u, hu⟩).mdifferentiable x
  rw [laplacian_rpow (LeviCivita g) g p
    (hu.mdifferentiable (by simp)) hpos hgrad]
  have hc : 0 ≤ p * u x ^ (p - 1) :=
    mul_nonneg (zero_le_one.trans hp) (Real.rpow_nonneg (hpos x).le _)
  have hg : 0 ≤ (p * (p - 1) * u x ^ (p - 2)) *
      g.inner x (gradientFun g u x) (gradientFun g u x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hp) (sub_nonneg.mpr hp))
      (Real.rpow_nonneg (hpos x).le _)) (metric_inner_self_nonneg g x _)
  have hpow : u x ^ (p - 1) * u x = u x ^ p := by
    rw [← Real.rpow_add_one (hpos x).ne']
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left ha hc
  have he : p * u x ^ (p - 1) * (Q * u x) = p * Q * u x ^ p := by
    rw [show p * u x ^ (p - 1) * (Q * u x) = p * Q * (u x ^ (p - 1) * u x) by ring,
      hpow]
  rw [mul_add, he] at hm
  linarith only [hm, hg]

end RicciFlow.Analysis.Parabolic
