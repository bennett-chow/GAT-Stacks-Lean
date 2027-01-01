/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Critical
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Operator.HessianAlgebra

/-! # The centered potential in spatial blow-down charts

With length scale `c`, the rescaled metric is `c²g` and the centered potential
is `c(f−f(p))`. Hamilton's normalization controls its gradient length. The
contracted Bianchi identity forces its limiting gradient into the Ricci kernel.
-/

open Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The normalization that preserves the gradient length under spatial homothety. -/
def centeredPotential (f : C^∞⟮I₄, M; ℝ⟯) (c : ℝ) (p : M) : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨fun y => c * (f y - f p), contMDiff_const.mul (f.contMDiff.sub contMDiff_const)⟩

omit [IsManifold I₄ ∞ M] [T3Space M] in
@[simp] theorem centeredPotential_center (c : ℝ) (p : M) : centeredPotential f c p p = 0 := by
  simp [centeredPotential]

omit [T3Space M] in
theorem grad_centeredPotential {c : ℝ} (hc : 0 < c) (p x : M) :
    gradFun (scaleMetric (c ^ 2) (sq_pos_of_pos hc) g) (centeredPotential f c p) x =
      c⁻¹ • gradFun g f x := by
  let G := scaleMetric (c ^ 2) (sq_pos_of_pos hc) g
  let u : M → ℝ := fun y => f y - f p
  have hu : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) u x :=
    (f.contMDiff.sub contMDiff_const).mdifferentiable (by simp) x
  change gradFun G (c • u) x = _
  rw [Connection.gradFun_const_smul G c hu]
  have H : gradFun G u x = (c^2)⁻¹ • gradFun g f x := by
    apply Eq.symm
    apply gradFun_unique
    intro v
    rw [scaleMetric_inner, map_smul, smul_apply, smul_eq_mul, inner_gradFun]
    change (c ^ 2) * ((c ^ 2)⁻¹ * mvfderiv (I := I₄) f x v) =
      mvfderiv (I := I₄) (fun y => f y - f p) x v
    rw [mvfderiv_fun_sub (f.contMDiff.mdifferentiable (by simp) x)
      (mdifferentiableAt_const (c := f p)), mvfderiv_const]
    simp [hc.ne']
  rw [H, smul_smul]
  congr 1
  field_simp

/-- The length identity is exact at every point, at every positive scale. -/
theorem centeredPotential_energy (hs : SteadySolitonEquations g f) {c : ℝ} (hc : 0 < c) (p x : M) :
    let G := scaleMetric (c ^ 2) (sq_pos_of_pos hc) g
    let v := gradFun G (centeredPotential f c p) x
    G.inner x v v = 1 - c ^ 2 * metricScalarAt G x := by
  dsimp only
  rw [grad_centeredPotential hc, scaleMetric_inner, metricScalarAt_scaleMetric]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have h := hs.hamilton x
  field_simp [hc.ne']
  nlinarith only [h]

/-- The contracted soliton Bianchi identity with all factors of the scale explicit. -/
theorem centeredPotential_ricci (hs : SteadySolitonEquations g f) {c : ℝ} (hc : 0 < c)
    (p x : M) (v : TangentSpace I₄ x) :
    let G := scaleMetric (c ^ 2) (sq_pos_of_pos hc) g
    (-2 : ℝ) * ricciTensor G x (gradFun G (centeredPotential f c p) x) v =
      c * mvfderiv (I := I₄) (metricScalarAt G) x v := by
  dsimp only
  rw [grad_centeredPotential hc, ricciTensor_scaleMetric]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hsc : metricScalarAt (scaleMetric (c ^ 2) (sq_pos_of_pos hc) g) =
      ((c^2)⁻¹ • metricScalarAt g) := funext fun y => metricScalarAt_scaleMetric _ _ g y
  rw [hsc]
  have he := congrArg (fun L => L v)
    (const_smul_mfderiv (I := I₄) (𝕜 := ℝ)
      ((metricScalar_smooth g).mdifferentiable (by simp) x) (c ^ 2)⁻¹)
  change (-2 : ℝ) * (c⁻¹ * _) =
    c * mvfderiv (I := I₄) ((c ^ 2)⁻¹ • metricScalarAt g) x v
  have he' : mvfderiv (I := I₄) ((c ^ 2)⁻¹ • metricScalarAt g) x v =
      (c ^ 2)⁻¹ * mvfderiv (I := I₄) (metricScalarAt g) x v := he
  have hbi : mvfderiv (I := I₄) (metricScalarAt g) x v =
      -2 * ricciTensor g x (gradFun g f x) v := by
    have h := gradientRicciSoliton_differential_scalar hs.soliton x v
    rw [differential1FormFun_apply_eq_mvfderiv] at h
    change _ = 2 * ricciTensor g x (gradFun g (fun y => -f y) x) v at h
    rw [Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) x), map_neg] at h
    change _ = 2 * -ricciTensor g x (gradFun g f x) v at h
    exact h.trans (by ring)
  rw [he', hbi]
  field_simp

/-- The rescaled Hessian tends to zero as soon as the rescaled Ricci tensor
is locally bounded. The identity can be differentiated before taking limits. -/
theorem centeredPotential_hessian (hs : SteadySolitonEquations g f) {c : ℝ} (hc : 0 < c)
    (p x : M) (v w : TangentSpace I₄ x) :
    let G := scaleMetric (c ^ 2) (sq_pos_of_pos hc) g
    hessFun G (centeredPotential f c p) x v w = c * ricciTensor G x v w := by
  dsimp only
  rw [hessFun_scaleMetric, ricciTensor_scaleMetric]
  change hessFun g (c • (fun y => f y + -(f p))) x v w = _
  rw [hessFun_smul]
  change c * hessFun g (fun y => f y + -(f p)) x v w = _
  rw [Operator.hessFun_add_const]
  congr 1
  have h := hs.soliton x v w
  have hn : ⇑(-f) = (-1 : ℝ) • (f : M → ℝ) := by ext y; simp
  rw [hn, hessFun_smul, zero_div, zero_mul] at h
  change ricciTensor g x v w + (-1) * hessFun g f x v w = 0 at h
  linarith

end BryantBlueprint.SphericalEnd
