/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiAxial
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.Tactic

/-! # Scalar tensor product rules for the Bianchi decomposition -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] in
/-- Covariant Leibniz rule for a genuine smooth scalar multiple of a two-tensor. -/
theorem bianchi_scalar_tensor_covariant_derivative (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v : Fin 3 → TangentSpace I x) :
    metricNabla0S g (tensor0SFieldSmulByFun ∞ φ hφ A) x v =
      mvfderiv (I := I) φ x (v 0) * A x ![v 1,v 2] +
        φ x * metricNabla0S g A x v := by
  classical
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 0)
  let V : Fin 2 → ContMDiffSection I E ∞ (TangentSpace I) := fun a =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (v a.succ)).choose
  have hV (a : Fin 2) : V a x = v a.succ :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (v a.succ)).choose_spec
  have hv : Fin.cons (X x) (fun a => V a x) = v := by
    ext a
    induction a using Fin.cases with
    | zero => simpa using hX
    | succ a => simpa using hV a
  conv_lhs => rw [metricNabla0S_apply, ← hv, totalNabla0SFun_apply_section]
  have heval := nabla0SFun_eval_smooth_slots (metricCov g) X V
    (tensor0SFieldSmulByFun ∞ φ hφ A) x
  have hA := nabla0SFun_eval_smooth_slots (metricCov g) X V A x
  have hd := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (hφ.mdifferentiable (by simp) x)
    ((tensor0SField_eval_smooth_slots_contMDiffAt A V x).mdifferentiableAt
      (by simp))
  simp only [tensor0SField_smulByFun_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul] at heval
  rw [hd] at heval
  simp only [← Finset.mul_sum] at heval
  rw [heval]
  rw [metricNabla0S_apply, ← hv, totalNabla0SFun_apply_section, hA]
  have hslots : (fun a => V a x) = ![V 0 x,V 1 x] := by
    ext a
    fin_cases a <;> rfl
  simp only [hslots, Fin.cons_zero]
  have h1 : (Fin.cons (X x) ![V 0 x,V 1 x] :
      Fin 3 → TangentSpace I x) 1 = V 0 x := rfl
  have h2 : (Fin.cons (X x) ![V 0 x,V 1 x] :
      Fin 3 → TangentSpace I x) 2 = V 1 x := rfl
  rw [h1, h2]
  ring

omit [I.Boundaryless] in
/-- If the fixed test slot annihilates A, the scalar derivative term in
its weighted divergence vanishes. This applies to both radial and top lines. -/
theorem bianchi_scalar_tensor_divergence_of_test_annihilation
    (g : SmoothRiemannianMetric I M) (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (φ : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (ha : ∀ U : TangentSpace I x, A x ![U,V] = 0) :
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff A) x ![V] =
      φ x * covDiv0SField g A x ![V] := by
  classical
  rw [covDiv_twoTensor_eq_sum_orthonormal g _ x b ho V,
    covDiv_twoTensor_eq_sum_orthonormal g A x b ho V]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd := bianchi_scalar_tensor_covariant_derivative g A φ φ.contMDiff x ![b i,b i,V]
  change metricNabla0S g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff A) x
      ![b i,b i,V] = _
  change metricNabla0S g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff A) x
      ![b i,b i,V] = mvfderiv I φ x (b i) * A x ![b i,V] +
        φ x * metricNabla0S g A x ![b i,b i,V] at hd
  simpa only [ha, mul_zero, zero_add] using hd

end RicciFlow.VolumeDichotomy
