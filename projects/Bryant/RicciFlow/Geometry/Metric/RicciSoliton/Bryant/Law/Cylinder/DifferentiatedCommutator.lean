/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CurvatureSlot

/-! # The differentiated Ricci identity on covariant tensors of arbitrary rank

Insert parallel test vectors at the point where the identity is differentiated.
For each curvature action the product rule gives one derivative of the tensor
and one derivative of the curvature acting in that same covariant slot. -/

noncomputable section
open Manifold Set Bundle
open scoped Manifold ContDiff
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
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

omit [T3Space M] in
private theorem eval_updated_slots {k : ℕ} (V : Fin k → Vec) (j : Fin k) (W : Vec) (y : M) :
    (fun i => Function.update V j W i y) = Function.update (fun i => V i y) j (W y) := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Function.update_of_ne h]

/-- Differentiate the tensor evaluation with just one moving slot. -/
theorem differential_single_slot (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (A : Field k)
    (V : Fin k → Vec) (j : Fin k) (W : Vec) (x : M) (d : TangentSpace I₄ x)
    (hV : ∀ i ≠ j, (LeviCivita g) (V i) x d = 0) :
    mvfderiv (I := I₄) (fun y => A y (Function.update (fun i => V i y) j (W y))) x d =
      metricNabla0S g A x (Fin.cons d (Function.update (fun i => V i x) j (W x))) +
      A x (Function.update (fun i => V i x) j ((LeviCivita g) W x d)) := by
  let S := Function.update V j W
  have h := differential_tensor_component g A S x d
  simp only [S, eval_updated_slots] at h
  rw [h]
  congr 1
  rw [Finset.sum_eq_single j]
  · rw [Function.update_self, Function.update_idem]
  · intro i _ hij
    apply (A x).map_coord_zero i
    rw [Function.update_self, Function.update_of_ne hij, hV i hij]
  · simp

/-- The two outer derivative positions can be commuted by curvature acting on
all the original slots and on the additional derivative slot. -/
theorem outer_third_commutator (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (A : Field k)
    (x : M) (u v w : TangentSpace I₄ x) (vs : Fin k → TangentSpace I₄ x) :
    let B := metricNabla0S g (metricNabla0S g (metricNabla0S g A)) x
    let D := metricNabla0S g A x
    B (metricTraceInput (I := I₄) u v (Fin.cons w vs)) -
        B (metricTraceInput (I := I₄) v u (Fin.cons w vs)) =
      -(D (Fin.cons (riemannOp (LeviCivita g) x u v w) vs) +
        ∑ i, D (Fin.cons w (Function.update vs i (riemannOp (LeviCivita g) x u v (vs i))))) := by
  dsimp only
  rw [metricNabla2_comm_apply g (metricNabla0S g A), Fin.sum_univ_succ]
  congr 2
  · congr 1
    funext i
    cases i using Fin.cases <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    cases j using Fin.cases with
    | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    | succ j =>
      by_cases h : j = i
      · subst i
        simp
      · have hh : j.succ ≠ i.succ := fun he => h (Fin.succ_injective _ he)
        simp [Function.update_of_ne h, Function.update_of_ne hh]

end BryantLaw
