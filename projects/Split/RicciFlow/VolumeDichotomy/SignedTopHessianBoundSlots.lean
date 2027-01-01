/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundIdentity

/-! # The eigenvalue Hessian uses no second derivative of an eigenfield -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
private theorem metricNabla_threeTensor_top_slots
    (g : SmoothRiemannianMetric I M) (T : Tensor0SField (I := I) (M := M) ∞ 3)
    (X Y n : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricNabla0S g T x ![X x,Y x,n x,n x] =
      mvfderiv I (fun y => T y ![Y y,n y,n y]) x (X x) -
        T x ![metricCov g (fun y => Y y) x (X x),n x,n x] -
        T x ![Y x,metricCov g (fun y => n y) x (X x),n x] -
        T x ![Y x,n x,metricCov g (fun y => n y) x (X x)] := by
  rw [metricNabla0S_apply]
  have h := totalNabla0SFun_apply_section 3 (metricCov g) X T x ![Y x,n x,n x]
  change totalNabla0SFun 3 (metricCov g) T x (Fin.cons (X x) ![Y x,n x,n x]) = _
  rw [h]
  have hv := nabla0SFun_eval_smooth_slots (metricCov g) X ![Y,n,n] T x
  have hs (y : M) : (fun a : Fin 3 => (![Y,n,n] a) y) = ![Y y,n y,n y] := by
    funext a
    fin_cases a <;> rfl
  simp_rw [hs] at hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hv
  have hl : Matrix.vecHead (Matrix.vecTail ![n,n]) = n := by rfl
  rw [hl] at hv
  have hup (j : Fin 3) (D : TangentSpace I x) :
      Function.update ![Y x,n x,n x] j D =
        (if j = 0 then ![D,n x,n x] else
          if j = 1 then ![Y x,D,n x] else ![Y x,n x,D]) := by
    funext a
    fin_cases j <;> fin_cases a <;> simp
  simp only [hup, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hv
  linarith only [hv]

/-- B is the actual differential of the eigenvalue on a neighborhood. Moving
slot corrections cancel its derivative-direction connection term. The right
side involves only ∇²A, ∇A and ∇n, and no second derivative of n or any frame. -/
theorem unit_eigenvalue_covariant_hessian_identity
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (B : Tensor0SField (I := I) (M := M) ∞ 1)
    (n X Y : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hB : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y, B y ![V] = mvfderiv I w y V)
    (hunit : ∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ U V : TangentSpace I y, A y ![U,V] = A y ![V,U])
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y)) :
    metricNabla0S g B x ![X x,Y x] =
      metricNabla0S g (metricNabla0S g A) x ![X x,Y x,n x,n x] +
        metricNabla0S g A x ![Y x,metricCov g (fun y => n y) x (X x),n x] +
        metricNabla0S g A x ![Y x,n x,metricCov g (fun y => n y) x (X x)] := by
  have hfirst : (fun y => B y ![Y y]) =ᶠ[𝓝 x]
      fun y => metricNabla0S g A y ![Y y,n y,n y] := by
    filter_upwards [hB,hunit,hsym,heigen.eventually_nhds] with y hyB hyunit hysym hyeigen
    exact (hyB (Y y)).trans
      (unit_eigenvalue_directional_eq_covariant_tensor g A n w y hyunit hysym hyeigen (Y y))
  rw [metricNabla_oneTensor_moving_frame, mvfderiv_eventuallyEq_congr (X x) hfirst,
    hB.self_of_nhds, unit_eigenvalue_directional_eq_covariant_tensor g A n w x
      hunit.self_of_nhds hsym.self_of_nhds heigen]
  have h := metricNabla_threeTensor_top_slots g (metricNabla0S g A) X Y n x
  linarith only [h]

end RicciFlow.VolumeDichotomy
