/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAffineMetric
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-! # Parallelism of the horizontal metric determined by an affine height -/
noncomputable section
open Set Filter MeasureTheory Topology Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open scoped Topology Manifold ContDiff
namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Sec" => ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

/-- A constant multiple of g minus the square of a parallel covector is
parallel as a genuine covariant 2-tensor. The covector is represented by its
metric dual smooth vector field. -/
theorem totalNabla_metric_minus_parallel_square (g : SmoothRiemannianMetric I M)
    (Z : Sec) (c : ℝ) (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (hZ : ∀ x (u : TangentSpace I x), LeviCivita g Z x u = 0)
    (hA : ∀ x (v : Fin 2 → TangentSpace I x), A x v = c * (g.inner x (v 0) (v 1) -
      g.inner x (Z x) (v 0) * g.inner x (Z x) (v 1))) (x : M) :
    totalNabla0SFun 2 (LeviCivita g) A x = 0 := by
  ext m
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (m 0)
  choose Y hY using fun i : Fin 2 => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (Fin.tail m i)
  have hm : m = Fin.cons (X x) (fun i => Y i x) := by
    rw [hX, funext hY, Fin.cons_self_tail]
  rw [hm, totalNabla0SFun_apply_section, nabla0SFun_eval_smooth_slots, Fin.sum_univ_two]
  let G (U V : Sec) := fun y => g.inner y (U y) (V y)
  let d (U : Sec) := LeviCivita g U x (X x)
  have hG (U V : Sec) : MDifferentiableAt I 𝓘(ℝ) (G U V) x :=
    (contMDiff_g_inner_of_smooth_sections g U V).mdifferentiableAt (by simp)
  have derivG (U V : Sec) : mvfderiv I (G U V) x (X x) =
      g.inner x (d U) (V x) + g.inner x (U x) (d V) := by
    exact (LeviCivita_isMetricCompatible g).apply U.mdifferentiableAt V.mdifferentiableAt (X x)
  have hfun : (fun p => A p (fun i => Y i p)) = fun p => c *
      ((G (Y 0) (Y 1) - (G Z (Y 0) * G Z (Y 1))) p) := funext fun p => hA p _
  rw [hfun, mvfderiv_const_mul I c ((hG _ _).sub ((hG _ _).mul (hG _ _))),
    mvfderiv_sub (hG _ _) ((hG _ _).mul (hG _ _))]
  simp only [smul_apply, smul_eq_mul, sub_apply]
  rw [show mvfderiv I (G Z (Y 0) * G Z (Y 1)) x (X x) =
      G Z (Y 0) x * mvfderiv I (G Z (Y 1)) x (X x) +
      G Z (Y 1) x * mvfderiv I (G Z (Y 0)) x (X x) from
      mvfderiv_mul_at (X x) (hG _ _) (hG _ _)]
  rw [derivG, derivG, derivG, hA, hA]
  have hz : d Z = 0 := hZ x _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [hz, map_zero, zero_apply, zero_add, Function.update_self,
    Function.update_of_ne h10, Function.update_of_ne h10.symm, G, d]
  ring

/-- Vanishing Hessian makes the gradient a parallel smooth section. -/
theorem parallel_gradFun_of_hess_zero (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x (u v : TangentSpace I x), hessFun g f x u v = 0)
    (x : M) (u : TangentSpace I x) :
    LeviCivita g (gradFun g f) x u = 0 := by
  by_contra h
  have he := (hessFun_eq_cov_grad g f.contMDiff x u (LeviCivita g (gradFun g f) x u)).symm
  exact ((g.pos x _ h).ne') (he.trans (hf x u _))

end BryantBlueprint
