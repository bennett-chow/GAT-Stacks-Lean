/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.DifferentialRoughLaplacian
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Differentiating the actual differential rough Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem nabla_covector_covzero
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 1)
    (X W : ContMDiffSection I E ∞ (TangentSpace I)) (x : M)
    (hW : (metricCov g (fun y => W y) x) (X x) = 0) :
    metricNabla0S g A x (vec2 (X x) (W x)) =
      mvfderiv (I := I) (fun y => A y (fun _ : Fin 1 => W y)) x (X x) := by
  have h := nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (metricCov g) X
    (fun _ : Fin 1 => W) A x
  rw [← totalNabla0SFun_apply_section] at h
  simp only [Fin.sum_univ_one, hW] at h
  have hz : A x (Function.update (fun _ : Fin 1 => W x) 0 0) = 0 :=
    (A x).map_update_zero _ 0
  rw [hz, sub_zero] at h
  have hs : Fin.cons (X x) (fun _ : Fin 1 => W x) = vec2 (X x) (W x) := by
    funext i
    fin_cases i <;> rfl
  rw [hs] at h
  exact h

/-- Differentiating the actual differential rough-Laplacian identity retains
both the Ricci derivative and the derivative of the gradient. -/
theorem metricNabla_roughLap_differential_apply
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) (v w : TangentSpace I x) :
    metricNabla0S g (roughLap0SField g (duSec u hu)) x (vec2 v w) =
      metricNabla0S g
        (duSec (laplacian (metricCov g) g u) (contMDiff_laplacian_leviCivita g hu)) x
          (vec2 v w) +
      metricNablaRic g x (vec3 v w (gradientFun g u x)) +
      metricRicci g x (vec2 w ((metricCov g (gradientFun g u) x) v)) := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨W, hW, hDW⟩ := TensorLieDeriv.exists_cov_zero_at_apply (I := I) (metricCov g) x w
  let G : ContMDiffSection I E ∞ (TangentSpace I) := ⟨gradientFun g u, gradientFun_smooth g hu⟩
  let L := duSec (laplacian (metricCov g) g u) (contMDiff_laplacian_leviCivita g hu)
  have hD := nabla_covector_covzero g (roughLap0SField g (duSec u hu)) X W x (hDW X)
  have hL := nabla_covector_covzero g L X W x (hDW X)
  have hs2 (y : M) : (fun i : Fin 2 => (![W, G] i) y) = vec2 (W y) (G y) := by
    funext i
    fin_cases i <;> rfl
  have hR := nabla0SFun_eval_smooth_slots (𝕜 := ℝ) (metricCov g) X
    ![W, G] (metricRicci g) x
  rw [← totalNabla0SFun_apply_section] at hR
  have hReval :
      metricNablaRic g x (vec3 (X x) (W x) (G x)) =
        mvfderiv (I := I) (fun y => metricRicci g y (vec2 (W y) (G y))) x (X x) -
          metricRicci g x (vec2 (W x) ((metricCov g (fun y => G y) x) (X x))) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hDW X,
      hs2] at hR
    have hz : metricRicci g x (Function.update (vec2 (W x) (G x)) 0 0) = 0 :=
      (metricRicci g x).map_update_zero _ 0
    have hs3 : Fin.cons (X x) (vec2 (W x) (G x)) = vec3 (X x) (W x) (G x) := by
      funext i
      fin_cases i <;> rfl
    have hsU : Function.update (vec2 (W x) (G x)) 1
        ((metricCov g (fun y => G y) x) (X x)) =
        vec2 (W x) ((metricCov g (fun y => G y) x) (X x)) := by
      funext i
      fin_cases i <;> simp [vec2]
    rw [hz, zero_add, hs3, hsU] at hR
    exact hR
  have heq : (fun y => roughLap0SField g (duSec u hu) y (fun _ : Fin 1 => W y)) =
      (fun y => L y (fun _ : Fin 1 => W y) + metricRicci g y (vec2 (W y) (G y))) := by
    funext y
    rw [roughLap0SField_differential_apply]
    rfl
  have hLm : MDiffAt (fun y => L y (fun _ : Fin 1 => W y)) x :=
    (TensorMultilinear.contMDiff_tensor0SField_apply L (fun _ : Fin 1 => W)).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hRm : MDiffAt (fun y => metricRicci g y (vec2 (W y) (G y))) x :=
    by simpa only [hs2] using
      (TensorMultilinear.contMDiff_tensor0SField_apply (metricRicci g) ![W, G]).contMDiffAt
        |>.mdifferentiableAt (by simp)
  rw [heq, mvfderiv_fun_add hLm hRm, add_apply] at hD
  rw [← hL] at hD
  rw [hX, hW] at hD hReval
  change _ = _ + metricNablaRic g x (vec3 v w (G x)) +
    metricRicci g x (vec2 w ((metricCov g (fun y => G y) x) v))
  linarith [hD, hReval]

end RicciFlow.Geometry.Operator
