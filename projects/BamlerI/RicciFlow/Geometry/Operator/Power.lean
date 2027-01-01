/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
/-!
# Real-power differential identities

Two spatial derivatives suffice for the Laplacian chain rule. The actual
variable-power heat operator and gradient information are identified.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Laplacian chain rule for a positive real power only needs two spatial derivatives. -/
theorem laplacian_rpow_of_pos (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) {x : M} (hpos : 0 < f x) (p : ℝ) :
    laplacian (LeviCivita g) g (fun y => (f y) ^ p) x =
      p * (f x) ^ (p - 1) * laplacian (LeviCivita g) g f x +
        p * (p - 1) * (f x) ^ (p - 2) * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hphi : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ (fun y => y ^ p) z := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl hz)).differentiableAt
  have hphi' : DifferentiableAt ℝ (deriv (fun y : ℝ => y ^ p)) (f x) := by
    rw [Real.deriv_rpow_const']
    exact ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hpos.ne')).const_mul p).differentiableAt
  have hh := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi hphi'
    (Eventually.of_forall (hf.mdifferentiable (by norm_num)))
    ((gradientFun_contMDiffAt_one g hf.contMDiffAt).mdifferentiableAt one_ne_zero)
  rw [Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const] at hh
  have he : p - 1 - 1 = p - 2 := by ring
  rw [he] at hh
  convert hh using 1
  ring

/-- Information of a positive power is exactly the weighted original gradient square. -/
theorem gradient_rpow_information (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hpos : 0 < f x) (p : ℝ) :
    g.inner x (gradientFun g (fun y => (f y) ^ p) x)
      (gradientFun g (fun y => (f y) ^ p) x) / (f x) ^ p =
        p ^ 2 * (f x) ^ (p - 2) * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  rw [gradientFun_comp g (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).differentiableAt hf,
    Real.deriv_rpow_const]
  simp only [map_smul,smul_apply,smul_eq_mul]
  have he : (f x) ^ (p - 1) * (f x) ^ (p - 1) / (f x) ^ p = (f x) ^ (p - 2) := by
    rw [← Real.rpow_add hpos,← Real.rpow_sub hpos]
    congr 1
    ring
  calc
    _ = p ^ 2 * ((f x) ^ (p - 1) * (f x) ^ (p - 1) / (f x) ^ p)*
        g.inner x (gradientFun g f x) (gradientFun g f x) := by ring
    _ = _ := by rw [he]

/-- The actual heat operator of a variable real power of a positive heat solution. -/
theorem heat_variable_rpow_operator (g : SmoothRiemannianMetric I M)
    {u : ℝ → M → ℝ} {p : ℝ → ℝ} {t p' : ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t)) {x : M} (hpos : 0 < u t x)
    (hp : p t ≠ 0) (hp' : HasDerivAt p p' t)
    (htime : HasDerivAt (fun r => u r x) (laplacian (LeviCivita g) g (u t) x) t) :
    deriv (fun r => (u r x) ^ (p r)) t -
      laplacian (LeviCivita g) g (fun y => (u t y) ^ (p t)) x =
        p' / (p t) * ((u t x) ^ (p t) * Real.log ((u t x) ^ (p t))) -
          (p t - 1) / (p t) * (g.inner x (gradientFun g (fun y => (u t y) ^ (p t)) x)
            (gradientFun g (fun y => (u t y) ^ (p t)) x) / (u t x) ^ (p t)) := by
  rw [(htime.rpow hp' hpos).deriv,laplacian_rpow_of_pos g hu hpos,
    gradient_rpow_information g (hu.mdifferentiable (by norm_num) x) hpos,Real.log_rpow hpos]
  field_simp
  ring
end DifferentialGeometry.Geometry.Operator
