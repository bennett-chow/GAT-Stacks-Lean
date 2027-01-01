/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Frame
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Local calculus of the scalar comparison

Here `φ` denotes the translated reference profile. The soliton potential uses
the positive convention, so the weighted Laplacian has weight `-f`. -/

set_option autoImplicit false
noncomputable section

open Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace BryantComparison

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {φ : ℝ → ℝ}

/-- The scalar comparison function as a smooth function on the soliton. -/
def difference (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨metricScalarAt g, metricScalar_smooth g⟩ -
    ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩

omit [SigmaCompactSpace M] in
@[simp] theorem difference_apply (hφ : ContDiff ℝ ∞ φ) (x : M) :
    difference g f hφ x = metricScalarAt g x - φ (f x) := rfl

omit [SigmaCompactSpace M] in
/-- The contracted soliton Bianchi identity in the positive potential convention. -/
theorem Local.scalar_differential (hs : PositiveSolitonChart g f) (x : M) (Y : TangentSpace I₄ x) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) (metricScalarAt g) x Y : ℝ) =
      (-2 : ℝ) * ricciTensor g x (gradFun g f x) Y := by
  have hsol := hs.soliton
  have h := gradientRicciSoliton_differential_scalar hsol x Y
  rw [differential1FormFun_apply_eq_mvfderiv] at h
  change _ = 2 * ricciTensor g x (gradFun g (fun y => -f y) x) Y at h
  rw [Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x), map_neg] at h
  change _ = 2 * -ricciTensor g x (gradFun g f x) Y at h
  change mvfderiv (I := I₄) (metricScalarAt g) x Y = _
  change mvfderiv (I := I₄) (metricScalarAt g) x Y = 2 * -ricciTensor g x (gradFun g f x) Y at h
  exact h.trans (by ring)

theorem scalar_differential (hs : NormalizedSmoothSoliton g f) (x : M) (Y : TangentSpace I₄ x) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) (metricScalarAt g) x Y : ℝ) =
      (-2 : ℝ) * ricciTensor g x (gradFun g f x) Y :=
  Local.scalar_differential hs.toChart x Y

omit [SigmaCompactSpace M] in
/-- Differential of the actual comparison function in an arbitrary tangent direction. -/
theorem Local.difference_differential (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (Y : TangentSpace I₄ x) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) (difference g f hφ) x Y : ℝ) =
      (-2 : ℝ) * ricciTensor g x (gradFun g f x) Y -
        deriv φ (f x) * g.inner x (gradFun g f x) Y := by
  rw [← inner_gradFun g (difference g f hφ) x Y]
  change g.inner x (gradFun g (fun y => metricScalarAt g y - φ (f y)) x) Y = _
  rw [Connection.gradFun_sub g (h := fun y : M => φ (f y))
      ((metricScalar_smooth g).mdifferentiable (by simp) x)
      ((hφ.contMDiff.comp f.contMDiff).mdifferentiable (by simp) x),
    Operator.gradFun_comp g (hφ.differentiable (by simp) (f x))
      (f.contMDiff.mdifferentiable (by simp) x)]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    inner_gradFun g (metricScalarAt g) x Y, Local.scalar_differential hs x Y]

theorem difference_differential (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ)
    (x : M) (Y : TangentSpace I₄ x) :
    (mfderiv I₄ 𝓘(ℝ, ℝ) (difference g f hφ) x Y : ℝ) =
      (-2 : ℝ) * ricciTensor g x (gradFun g f x) Y -
        deriv φ (f x) * g.inner x (gradFun g f x) Y :=
  Local.difference_differential hs.toChart hφ x Y

omit [SigmaCompactSpace M] in
private theorem weightedLaplacian_sub (weight u v : C^∞⟮I₄, M; ℝ⟯) (x : M) :
    weightedLaplacian g weight (u - v) x =
      weightedLaplacian g weight u x - weightedLaplacian g weight v x := by
  have he : u - v = u + (-1 : ℝ) • v := by simp [sub_eq_add_neg]
  rw [he, weightedLaplacian_add, weightedLaplacian_const_smul]
  ring

omit [SigmaCompactSpace M] in
/-- Subtraction of the weighted scalar-curvature and profile equations, valid also at a tip. -/
theorem Local.laplacian_difference (hs : PositiveSolitonChart g f) (hφ : ContDiff ℝ ∞ φ) (x : M) :
    weightedLaplacian g (-f) (difference g f hφ) x =
      -2 * normSq0S g x 2 (metricRicciAt g x) -
        ((1 - metricScalarAt g x) * deriv (deriv φ) (f x) + deriv φ (f x)) := by
  have hprofile := hs.toSteadySolitonEquations.weightedLaplacian_profile hφ x
  have hsol := hs.soliton
  have hscalar := gradientRicciSoliton_weightedLaplacian_scalar hsol x
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
  let F : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => φ (f y), hφ.contMDiff.comp f.contMDiff⟩
  change weightedLaplacian g (-f) (R - F) x = _
  rw [weightedLaplacian_sub (g := g) (-f) R F x]
  change weightedLaplacian g (-f) R x = _ at hscalar
  change weightedLaplacian g (-f) F x = _ at hprofile
  rw [hscalar, hprofile]
  ring

theorem laplacian_difference (hs : NormalizedSmoothSoliton g f) (hφ : ContDiff ℝ ∞ φ) (x : M) :
    weightedLaplacian g (-f) (difference g f hφ) x =
      -2 * normSq0S g x 2 (metricRicciAt g x) -
        ((1 - metricScalarAt g x) * deriv (deriv φ) (f x) + deriv φ (f x)) :=
  Local.laplacian_difference hs.toChart hφ x

omit [T3Space M] [SigmaCompactSpace M] in
/-- Extend the normalized positive gradient to an orthonormal basis. -/
theorem exists_gradient_frame (x : M) (hx : gradFun g f x ≠ 0) :
    ∃ (q : ℝ) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)),
      0 < q ∧ q ^ 2 = g.inner x (gradFun g f x) (gradFun g f x) ∧
        IsMetricOrthonormal g x b ∧ gradFun g f x = q • b 0 := by
  let X := gradFun g f x
  let q := Real.sqrt (g.inner x X X)
  have hpos : 0 < g.inner x X X := g.pos x X hx
  have hq : 0 < q := Real.sqrt_pos.2 hpos
  have hq₂ : q ^ 2 = g.inner x X X := Real.sq_sqrt hpos.le
  have hu : g.inner x (q⁻¹ • X) (q⁻¹ • X) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, ← hq₂]
    field_simp
  have hdim : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  obtain ⟨b, hb, h₀⟩ := exists_frame_with_normal g x hdim _ hu
  refine ⟨q, b, hq, hq₂, hb, ?_⟩
  rw [h₀, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

end BryantComparison
