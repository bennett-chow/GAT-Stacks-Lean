/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNorm

/-! # The actual lowered-gradient Hessian estimate on a smooth eigenline patch -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The Hessian here is the genuine physical lowered-gradient derivative.
Only tensor curvature jets and a first eigenfield derivative enter the estimate. -/
theorem unit_eigenvalue_physical_hessian_norm_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hunit : ∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ U V : TangentSpace I y, A y ![U,V] = A y ![V,U])
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y))
    {A₁ A₂ N : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hN : 0 ≤ N)
    (hjet₁ : Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) ≤ A₁)
    (hjet₂ : Real.sqrt (normSq0S g x 4 (metricNabla0S g (metricNabla0S g A) x)) ≤ A₂)
    (hnD : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      tangentMetricNorm g x (metricCov g (fun y => n y) x D) ≤ N) :
    let Wgrad : SmoothTangentField (I := I) (M := M) :=
      ⟨gradFun g w,gradFun_contMDiff_total g w.contMDiff⟩
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) Wgrad) x)) ≤ 4*(A₂+2*A₁*N) := by
  intro Wgrad
  apply unit_eigenvalue_covariant_hessian_norm_bound g hdim A
    (partialEval0SField (metricTensorField g) Wgrad) n w x
  · exact Filter.Eventually.of_forall fun y V => lowered_gradient_covector_apply g w Wgrad y rfl V
  · exact hunit
  · exact hsym
  · exact heigen
  · exact hA₁
  · exact hA₂
  · exact hN
  · exact hjet₁
  · exact hjet₂
  · exact hnD

end RicciFlow.VolumeDichotomy
