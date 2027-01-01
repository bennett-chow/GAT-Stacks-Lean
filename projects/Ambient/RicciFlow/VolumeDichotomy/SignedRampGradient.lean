/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRampDissipation
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTest

/-! # Differentiating the actual scalar multiplier in the Gaussian dissipation estimate -/
noncomputable section
open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The derivative of M₁=λJ'(q) is controlled by the actual two gradients.
Neither q nor its gradient is replaced by smoothing the lower eigenvectors. -/
theorem signed_ramp_multiplier_gradient_bound (g : SmoothRiemannianMetric I M)
    (u q : C^∞⟮I, M; ℝ⟯) (J : ℝ → ℝ) (hJ : ContDiff ℝ ∞ J) (x : M)
    (hu : 0 ≤ u x) (hθ : 0 ≤ deriv J (q x)) (h₂ : 0 ≤ deriv (deriv J) (q x)) :
    let θ : C^∞⟮I, M; ℝ⟯ := ⟨fun y => deriv J (q y),
      (contDiff_infty_iff_deriv.mp hJ).2.contMDiff.comp q.contMDiff⟩
    Real.sqrt (normGradSqFun g (u*θ) x) ≤
      deriv J (q x) * Real.sqrt (normGradSqFun g u x) +
        u x * deriv (deriv J) (q x) * Real.sqrt (normGradSqFun g q x) := by
  intro θ
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm (V : TangentSpace I x) : ‖V‖ = Real.sqrt (g.inner x V V) := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hd := (contDiff_infty_iff_deriv.mp hJ).2
  have hg : gradFun g θ x = deriv (deriv J) (q x) • gradFun g q x :=
    gradientFun_comp g (hd.differentiable (by simp) _) (q.contMDiff.mdifferentiableAt (by simp))
  have hp : gradFun g (u*θ : C^∞⟮I, M; ℝ⟯) x =
      u x • gradFun g θ x + θ x • gradFun g u x :=
    gradientFun_mul g (u.contMDiff.mdifferentiableAt (by simp))
      (θ.contMDiff.mdifferentiableAt (by simp))
  rw [normGradSqFun_def,normGradSqFun_def,normGradSqFun_def,← hnorm,← hnorm,← hnorm]
  change ‖gradFun g (u*θ : C^∞⟮I, M; ℝ⟯) x‖ ≤ _
  rw [hp,hg]
  have hθ' : θ x = deriv J (q x) := rfl
  have h := norm_add_le (u x • (deriv (deriv J) (q x) • gradFun g q x)) (θ x • gradFun g u x)
  rw [norm_smul,norm_smul,norm_smul,hθ'] at h
  rw [hθ']
  simpa only [Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hθ,abs_of_nonneg h₂,
    mul_assoc,add_comm] using h

omit [I.Boundaryless] [T2Space M] in
/-- The part of the multiplier derivative taking a derivative of the actual smooth ramp
is paid by half the exact negative chain-rule square and the stated remaining cost. -/
theorem signed_ramp_multiplier_gradient_paid (g : SmoothRiemannianMetric I M)
    (u q : C^∞⟮I, M; ℝ⟯) (J : ℝ → ℝ) (hJ : ContDiff ℝ ∞ J) (x : M)
    {a C X Y : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hXY : 0 ≤ X + Y)
    (hu : 0 ≤ u x) (hθ : 0 ≤ deriv J (q x)) (h₂ : 0 ≤ deriv (deriv J) (q x)) :
    let θ : C^∞⟮I, M; ℝ⟯ := ⟨fun y => deriv J (q y),
      (contDiff_infty_iff_deriv.mp hJ).2.contMDiff.comp q.contMDiff⟩
    C * Real.sqrt (normGradSqFun g (u*θ) x) * (X+Y) ≤
      C * deriv J (q x) * Real.sqrt (normGradSqFun g u x) * (X+Y) +
        u x * deriv (deriv J) (q x) *
          (a/2 * normGradSqFun g q x + C ^ 2 / a * (X^2+Y^2)) := by
  intro θ
  have hb := signed_ramp_multiplier_gradient_bound g u q J hJ x hu hθ h₂
  change Real.sqrt (normGradSqFun g (u*θ) x) ≤ _ at hb
  have hy := signed_ramp_gradient_young (C := C) ha (C ^ 2 / a) X Y
    (Real.sqrt (normGradSqFun g q x)) rfl
  rw [Real.sq_sqrt (normGradSqFun_nonneg g q x)] at hy
  have h₁ := mul_le_mul_of_nonneg_right hb (mul_nonneg hC hXY)
  have h₂' := mul_le_mul_of_nonneg_left hy (mul_nonneg hu h₂)
  nlinarith only [h₁,h₂']

end RicciFlow.VolumeDichotomy
