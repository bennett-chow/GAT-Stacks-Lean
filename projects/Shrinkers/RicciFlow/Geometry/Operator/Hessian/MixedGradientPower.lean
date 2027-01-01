/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Kato
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Gradient length of a mixed gradient-power observable

The product and natural-power rules, metric triangle inequality and scalar
Kato estimate control the spatial gradient of `|∇u|² |∇v|^(2n+4)`.
The estimate includes critical points and equal coordinates without division
by a gradient length. It supplies the observable-gradient term preceding
`eq_ealphf_square_nab2_nab_p` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- Explicit spatial gradient bound for the mixed observable, including critical points. -/
theorem sqrt_normGradSq_mixed_gradient_power_le
    (g : SmoothRiemannianMetric I M) (u v : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (n : ℕ) (x : M) :
    let Q := normGradSqFun g u
    let P := normGradSqFun g v
    Real.sqrt (normGradSqFun g (fun y => Q y * P y ^ (n + 2)) x) ≤
      2 * Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) * Real.sqrt (Q x) * P x ^ (n + 2) +
        2 * (n + 2 : ℝ) * Q x * P x ^ (n + 1) *
          Real.sqrt (normSq0S g x 2 (hessTensorAt g v x)) * Real.sqrt (P x) := by
  let Q := normGradSqFun g u
  let P := normGradSqFun g v
  have hQ := (normGradSqFun_contMDiff g hu).mdifferentiable (by simp) x
  have hP := (normGradSqFun_contMDiff g hv).mdifferentiable (by simp) x
  have hQ0 : 0 ≤ Q x := normGradSqFun_nonneg g u x
  have hP0 : 0 ≤ P x := normGradSqFun_nonneg g v x
  have hpow : gradientFun g (fun y => P y ^ (n + 2)) x =
      ((n + 2 : ℝ) * P x ^ (n + 1)) • gradientFun g P x := by
    simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat] using
      gradientFun_pow g (n + 1) hP
  have hprod : gradientFun g (fun y => Q y * P y ^ (n + 2)) x =
      (Q x * ((n + 2 : ℝ) * P x ^ (n + 1))) • gradientFun g P x +
        P x ^ (n + 2) • gradientFun g Q x := by
    rw [gradientFun_mul g (f := Q) (h := fun y => P y ^ (n + 2)) hQ
      (by simpa only [Pi.pow_def] using hP.pow (n + 2)), hpow, smul_smul]
  have ha : 0 ≤ Q x * ((n + 2 : ℝ) * P x ^ (n + 1)) :=
    mul_nonneg hQ0 (mul_nonneg (by positivity) (pow_nonneg hP0 _))
  have hb : 0 ≤ P x ^ (n + 2) := pow_nonneg hP0 _
  have htri := g.gNorm_add_le x
    ((Q x * ((n + 2 : ℝ) * P x ^ (n + 1))) • gradientFun g P x)
    (P x ^ (n + 2) • gradientFun g Q x)
  rw [Geometry.Riemannian.sqrt_inner_smul, Geometry.Riemannian.sqrt_inner_smul,
    abs_of_nonneg ha, abs_of_nonneg hb] at htri
  have hkp := sqrt_normGradSq_normGradSq_le g hv x
  have hkq := sqrt_normGradSq_normGradSq_le g hu x
  change Real.sqrt (g.inner x (gradientFun g (fun y => Q y * P y ^ (n + 2)) x)
    (gradientFun g (fun y => Q y * P y ^ (n + 2)) x)) ≤ _
  rw [hprod]
  calc
    _ ≤ (Q x * ((n + 2 : ℝ) * P x ^ (n + 1))) * Real.sqrt (normGradSqFun g P x) +
        P x ^ (n + 2) * Real.sqrt (normGradSqFun g Q x) := htri
    _ ≤ (Q x * ((n + 2 : ℝ) * P x ^ (n + 1))) *
        (2 * Real.sqrt (normSq0S g x 2 (hessTensorAt g v x)) * Real.sqrt (P x)) +
        P x ^ (n + 2) *
        (2 * Real.sqrt (normSq0S g x 2 (hessTensorAt g u x)) * Real.sqrt (Q x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hkp ha) (mul_le_mul_of_nonneg_left hkq hb)
    _ = _ := by ring

end DifferentialGeometry.Geometry.Operator
