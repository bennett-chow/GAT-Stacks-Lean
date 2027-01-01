/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.FrameRepresentation

/-! # Separating the curvature action in the true Brendle tensor equation -/

noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Connection

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {x : M}
  (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))

/-- Tensor identity for the transverse part of the curvature contraction. -/
theorem frameCurvatureAction_transverse (he : BryantComparison.IsMetricOrthonormal g x e)
    (a b : Fin 4) (s : ℝ) :
    let Rm := fun i j k l => metricRm04StandardAt g x (e i) (e j) (e k) (e l)
    frameCurvatureAction Rm (transverseMatrix s) a b =
      ricciTensor g x (e a) (e b) - (1-s)*Rm a 0 0 b := by
  let R := metricRm04StandardAt g x
  have h : IsAlgCurvForm R :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have htrace := ricci_eq_frame_trace g x e he (e a) (e b)
  have hswap (i) : R (e i) (e a) (e b) (e i) = R (e a) (e i) (e i) (e b) := by
    rw [h.anti_first (e i) (e a), h.anti_last (e a) (e i) (e b), neg_neg]
  change ricciTensor g x (e a) (e b) = ∑ i, R (e i) (e a) (e b) (e i) at htrace
  simp only [hswap] at htrace
  dsimp only [frameCurvatureAction, transverseMatrix]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [htrace, Fin.sum_univ_succ,
    Fin.sum_univ_succ (f := fun i : Fin 4 => R (e a) (e i) (e i) (e b))]
  simp only [ite_true, Fin.succ_ne_zero, ite_false]
  change R (e a) (e 0) (e 0) (e b)*s + _ = _
  ring

/-- The source remaining once the two leading tensor terms are removed. -/
def brendleFrameSource (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) (a b : Fin 4) : ℝ :=
  let R := metricScalarAt g x
  let Rc := fun i j => ricciTensor g x (e i) (e j)
  let df := fun i => g.inner x (gradFun g f x) (e i)
  2*R*(1-R)*metricRm04StandardAt g x (e a) (e 0) (e 0) (e b) +
    2*R*(∑ i, Rc i a * Rc i b) + 2*(∑ i, mvfderiv I₄ (metricScalarAt g) x (e i) *
      (Rc i a * df b + df a * Rc i b))

/-- Exact splitting of every component of the full Brendle deviation equation into
its curvature action, scalar multiple, transverse term and lower-order source. -/
theorem SteadySolitonEquations.brendleFrameEquation (hs : SteadySolitonEquations g f)
    {q : ℝ} (he : BryantComparison.IsMetricOrthonormal g x e) (hX : gradFun g f x = q • e 0)
    (a b : Fin 4) :
    let R := metricScalarAt g x
    let T := tensorFrameEntries e (brendleDeviation g f x)
    let Rm := fun i j k l => metricRm04StandardAt g x (e i) (e j) (e k) (e l)
    tensorFrameEntries e (weightedRoughLaplacian0S g (-f) (brendleDeviation g f) x) a b =
      -2*frameCurvatureAction Rm T a b - 2/3*R*T a b +
      (2*normSq0S g x 2 (metricRicciAt g x) - 2/3*R^2)*transverseMatrix R a b +
      brendleFrameSource e g f a b := by
  let T := tensorFrameEntries e (brendleDeviation g f x)
  let R := metricScalarAt g x
  let Rm := fun i j k l => metricRm04StandardAt g x (e i) (e j) (e k) (e l)
  let Rc := fun i j => ricciTensor g x (e i) (e j)
  let P := transverseMatrix R
  have hT (i j) : T i j = 3*Rc i j - R*P i j := by
    dsimp only [T, tensorFrameEntries]
    rw [brendleDeviation_apply, transverseMatrix_eq e hs he hX]
  have hsplit : frameCurvatureAction Rm T a b =
      3*frameCurvatureAction Rm Rc a b - R*frameCurvatureAction Rm P a b := by
    unfold frameCurvatureAction
    simp only [hT, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have hP : frameCurvatureAction Rm P a b = Rc a b-(1-R)*Rm a 0 0 b :=
    frameCurvatureAction_transverse e he a b R
  have hD := hs.weightedRough_brendleDeviation x e he (e a) (e b)
  dsimp only at hD ⊢
  rw [transverseMatrix_eq e hs he hX] at hD
  rw [show tensorFrameEntries e _ a b = _ from hD]
  change -6*frameCurvatureAction Rm Rc a b + 2*_*(P a b) + 2*R*_ + 2*_ =
    -2*frameCurvatureAction Rm T a b - 2/3*R*T a b +
      (2*normSq0S g x 2 (metricRicciAt g x)-2/3*R^2)*P a b + _
  rw [hsplit, hP, hT]
  unfold brendleFrameSource
  dsimp only [R, Rm, Rc, P]
  ring

end BryantBlueprint
