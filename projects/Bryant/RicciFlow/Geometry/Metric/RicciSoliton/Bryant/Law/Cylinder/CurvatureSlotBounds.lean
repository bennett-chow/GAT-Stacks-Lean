/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CurvatureSlot
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.BochnerEstimate

/-! # Bounds for curvature insertions in the differentiated tensor equation

The bounds use the Hilbert--Schmidt norms appearing in the spherical-end
hypotheses. Pairing a curvature vector with itself avoids a dimension factor. -/

noncomputable section
open Manifold Set Bundle
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

private theorem sqrt_le_of_pairing {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : r ≤ c * √r) : √r ≤ c := by
  by_cases hp : 0 < √r
  · apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [Real.sq_sqrt hr,h]
  · exact (le_of_not_gt hp).trans hc

/-- Riemann curvature acting on three unit frame vectors has length at most
the intrinsic four-tensor norm. -/
theorem riemann_frame_length_le (g : SmoothRiemannianMetric I₄ M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (i j k : Fin 4) :
    let Z := riemannOp (LeviCivita g) x (e i) (e j) (e k)
    √(g.inner x Z Z) ≤ √(normSq0S g x 4 (metricRm04 g x)) := by
  let Z := riemannOp (LeviCivita g) x (e i) (e j) (e k)
  have hp : g.inner x Z Z = metricRm04 g x (vec4 (I := I₄) (e i) (e j) (e k) Z) := by
    rw [metricRm04_apply, ← metricRm04StandardAt_apply, metricRm04StandardAt_eq_inner_riemannOp]
  apply sqrt_le_of_pairing (metric_inner_self_nonneg g x Z) (Real.sqrt_nonneg _)
  apply ((le_abs_self _).trans_eq (congrArg abs hp)).trans
  simpa [vec4, Fin.prod_univ_succ, he] using abs_apply_le_sqrt_normSq0S g x 4 e he
    (metricRm04 g x) (vec4 (I := I₄) (e i) (e j) (e k) Z)

/-- The curvature derivative in unit normal test sections is bounded by the
intrinsic norm of the covariant derivative of the Riemann tensor. -/
theorem curvatureSlot_derivative_length_le (g : SmoothRiemannianMetric I₄ M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (a i j k : Fin 4) :
    let V := fun b => parallelTestField g x (e b)
    let Z := (LeviCivita g) (curvatureSlot g (V i) (V j) (V k)) x (e a)
    √(g.inner x Z Z) ≤ √(normSq0S g x 5 (metricNabla0S g (metricRm04 g) x)) := by
  let V := fun b => parallelTestField g x (e b)
  let Z := (LeviCivita g) (curvatureSlot g (V i) (V j) (V k)) x (e a)
  have hV (b : Fin 4) : V b x = e b := (parallelTestField_spec g x (e b)).1
  have hd (b : Fin 4) : (LeviCivita g) (V b) x (e a) = 0 :=
    congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L (e a))
      (parallelTestField_spec g x (e b)).2
  have hp := curvatureSlot_derivative_inner g (V i) (V j) (V k) x (e a) Z (hd i) (hd j) (hd k)
  simp only [hV] at hp
  apply sqrt_le_of_pairing (metric_inner_self_nonneg g x Z) (Real.sqrt_nonneg _)
  apply ((le_abs_self _).trans_eq (congrArg abs hp)).trans
  simpa [vec4, Fin.prod_univ_succ, he] using abs_apply_le_sqrt_normSq0S g x 5 e he
    (metricNabla0S g (metricRm04 g) x) (Fin.cons (e a) (vec4 (I := I₄) (e i) (e j) (e k) Z))

omit [T3Space M] in
/-- A tensor evaluated on a frame tuple with one replaced slot gains exactly
the length of the replacement. -/
theorem abs_apply_frame_update_le (g : SmoothRiemannianMetric I₄ M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    {k : ℕ} (A : Tensor0SSpace k I₄ x) (σ : Fin k → Fin 4) (j : Fin k) (Z : TangentSpace I₄ x) :
    |A (Function.update (fun i => e (σ i)) j Z)| ≤
      √(normSq0S g x k A) * √(g.inner x Z Z) := by
  apply (abs_apply_le_sqrt_normSq0S g x k e he A _).trans_eq
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ h
    simp [Function.update_of_ne h,he]
  · simp

end BryantLaw
