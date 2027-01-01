/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Scaling
import RicciFlow.Geometry.Operator.Gradient.Affine
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization

/-! # Intrinsic gradient deficit and Hessian norm for the scaled physical potential -/
noncomputable section
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Equality as covariant tensors for the outward potential on the
unnormalized steady soliton. -/
theorem steady_hessTensorAt_eq_ricci (hs : gradientRicciSoliton g (-f) 0) (x : M) :
    hessTensorAt g f x = metricRicciAt g x := by
  ext V
  have hV : vec2 (V 0) (V 1) = V := by ext i; fin_cases i <;> simp [vec2]
  rw [← hV,hessTensorAt_apply,metricRicciAt_apply_eq_ricciTensor]
  have h := hs x (V 0) (V 1)
  have hneg : ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) = (-1:ℝ) • (f : M → ℝ) := by
    funext y
    simp
  rw [hneg,hessFun_smul] at h
  change _ + (-1:ℝ) * hessFun g f x (V 0) (V 1) = _ at h
  linarith

/-- Scaling lengths and the original potential by l turns twice the
intrinsic squared Hessian into the inverse metric scale times Ricci dissipation. -/
theorem scaled_potential_hessian_energy (hs : gradientRicciSoliton g (-f) 0)
    {l : ℝ} (hl : 0 < l) (x : M) :
    let G := scaleMetric (l^2) (sq_pos_of_pos hl) g
    2 * normSq0S G x 2 (hessTensorAt G (fun y => l * f y) x) =
      (l^2)⁻¹ * (2 * normSq0S g x 2 (metricRicciAt g x)) := by
  have h := normSq_hessTensorAt_scaleMetric_sqrt g f x (sq_pos_of_pos hl)
  rw [Real.sqrt_sq hl.le,steady_hessTensorAt_eq_ricci hs x] at h
  dsimp only
  rw [h]
  ring

omit [T2Space M] in
/-- The Hamilton identity makes the squared-gradient defect of raw l f
exactly the original scalar curvature on the metric scaled by l squared. -/
theorem scaled_potential_gradient_deficit {l E : ℝ} (hl : 0 < l) (x : M)
    (he : hamiltonEnergy g f x = E) :
    E - normGradSqFun (scaleMetric (l^2) (sq_pos_of_pos hl) g) (fun y => l * f y) x =
      metricScalarAt g x := by
  rw [normGradSqFun_scaleMetric,normGradSqFun_const_mul g (f.contMDiff.mdifferentiableAt (by simp))]
  change metricScalarAt g x + normGradSqFun g f x = E at he
  rw [← mul_assoc,inv_mul_cancel₀ (sq_pos_of_pos hl).ne',one_mul]
  linarith

end BryantBlueprint.SphericalEnd
