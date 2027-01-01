/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestBound
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric

/-! # The exact test derivative from intrinsic Hessian and projection norms -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The first derivative of the actual div C0 test is controlled by natural
physical norms of dw, db, ∇P0 and Hess w. No frame-second jet is assumed. -/
theorem bianchiHorizontalTestField_derivative_bound
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 3 = n x)
    (δ W₀ B₀ W₁ B₁ P₁ W₂ : ℝ) (hδ : 0 < δ) (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀)
    (hden : δ ≤ w x - b x / 2) (hw : |w x| ≤ W₀) (hb : |b x| ≤ B₀)
    (hW₁ : Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hB₁ : Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hP₁ : Real.sqrt (normSq0S g x 3
      (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P₁)
    (hW₂ : Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) (bianchiTopGradient g w)) x)) ≤ W₂)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let A₀ := 8 * W₀ / δ
    let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g)
        (bianchiHorizontalTestField g ν n w α)) x)) ≤
        4 * (A₁ * W₁ + A₀ * (P₁ * W₁ + W₂)) := by
  apply bianchiHorizontalTestField_derivative_bound_of_hessian_components g ν n w b α x
    basis ho hν hn δ W₀ B₀ W₁ B₁ P₁ W₂ hδ hW₀ hB₀ hden hw hb hW₁ hB₁ hP₁
  · intro i j
    rw [← metricNabla_lowered_field_apply g (bianchiTopGradient g w) x (basis i) (basis j)]
    have h := abs_apply_le_norm0S g x 2
      (metricNabla0S g (partialEval0SField (metricTensorField g) (bianchiTopGradient g w)) x)
      ![basis i,basis j]
    norm_num [Fin.prod_univ_succ, ho] at h
    exact h.trans hW₂
  · exact hα

end RicciFlow.VolumeDichotomy
