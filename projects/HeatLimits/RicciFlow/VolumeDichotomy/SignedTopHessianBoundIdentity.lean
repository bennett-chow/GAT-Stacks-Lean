/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiAxial
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar

/-! # Intrinsic eigenvalue differentiation without second eigenfield jets -/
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
/-- A covector is differentiated by the actual connection. The moving slot
term is retained; no synchronous extension is assumed. -/
theorem metricNabla_oneTensor_moving_frame
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 1)
    (X Y : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricNabla0S g A x ![X x,Y x] =
      mvfderiv I (fun y => A y ![Y y]) x (X x) -
        A x ![metricCov g (fun y => Y y) x (X x)] := by
  rw [metricNabla0S_apply]
  have h := totalNabla0SFun_apply_section 1 (metricCov g) X A x ![Y x]
  change totalNabla0SFun 1 (metricCov g) A x (Fin.cons (X x) ![Y x]) = _
  rw [h]
  have hv := nabla0SFun_eval_smooth_slots (metricCov g) X ![Y] A x
  have hs (y : M) : (fun a : Fin 1 => (![Y] a) y) = ![Y y] := by
    funext a
    fin_cases a; rfl
  simp_rw [hs] at hv
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hv
  have hu : Function.update ![Y x] (0 : Fin 1)
      (metricCov g (fun y => Y y) x (X x)) =
        ![metricCov g (fun y => Y y) x (X x)] := by
    funext a
    fin_cases a; simp
  rw [hu] at hv
  linarith only [hv]

/-- Unit normalization and the actual eigen-covector relation remove every
first derivative of the eigenfield from the eigenvalue differential. -/
theorem unit_eigenvalue_directional_eq_covariant_tensor
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hunit : g.inner x (n x) (n x) = 1)
    (hsym : ∀ U V : TangentSpace I x, A x ![U,V] = A x ![V,U])
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y)) (D : TangentSpace I x) :
    mvfderiv I w x D = metricNabla0S g A x ![D,n x,n x] := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x D
  have h := bianchi_eigenfield_covariant_derivative g A n X n w x heigen
  rw [hX,hunit,mul_one,hsym,heigen.self_of_nhds,g.symm] at h
  linarith only [h]

end RicciFlow.VolumeDichotomy
