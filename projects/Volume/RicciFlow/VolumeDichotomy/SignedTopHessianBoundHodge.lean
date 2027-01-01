/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundPhysical
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundSymmetry
import RicciFlow.VolumeDichotomy.SignedBianchiSpectral

/-! # The intrinsic Hessian consumer for the actual horizontal Hodge top field -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology Matrix
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Actual Hodge eigenfields give the physical scalar Hessian bound directly;
there is no second derivative hypothesis on the synchronous extension. -/
theorem hodge_top_physical_hessian_norm_bound
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b)
    (u : Fin 3 → C^∞⟮I, M; ℝ⟯) (w : C^∞⟮I, M; ℝ⟯)
    (hunit : ∀ᶠ y in 𝓝 x,
      g.inner y (topCoefficientsField G.horizontal u y) (topCoefficientsField G.horizontal u y) = 1)
    (heigen : ∀ᶠ y in 𝓝 x, horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ
      (fun j => u j y) = w y • (fun j => u j y))
    {A₁ A₂ N : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hN : 0 ≤ N)
    (hjet₁ : Real.sqrt (normSq0S g x 3
      (metricNabla0S g (signedPlaneTensor g G.normal) x)) ≤ A₁)
    (hjet₂ : Real.sqrt (normSq0S g x 4
      (metricNabla0S g (metricNabla0S g (signedPlaneTensor g G.normal)) x)) ≤ A₂)
    (hnD : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      tangentMetricNorm g x (metricCov g
        (fun y => topCoefficientsField G.horizontal u y) x D) ≤ N) :
    let Wgrad : SmoothTangentField (I := I) (M := M) :=
      ⟨gradFun g w,gradFun_contMDiff_total g w.contMDiff⟩
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) Wgrad) x)) ≤ 4*(A₂+2*A₁*N) := by
  apply unit_eigenvalue_physical_hessian_norm_bound g hdim (signedPlaneTensor g G.normal)
    (topCoefficientsField G.horizontal u) w x hunit
  · exact Filter.Eventually.of_forall fun y U V => signedPlaneTensor_symmetric g G.normal y U V
  · exact signedPlaneTensor_top_field_eigen_germ g f hdim x b G u w heigen
  · exact hA₁
  · exact hA₂
  · exact hN
  · exact hjet₁
  · exact hjet₂
  · exact hnD

end RicciFlow.VolumeDichotomy
