/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.DifferentiatedCommutator

/-! # Commuting the inner two positions of a third covariant derivative

The formula differentiates the Ricci identity itself. The two terms for each
original slot are the action of curvature on the derivative of the tensor and
the action of the derivative of curvature on the original tensor. -/

noncomputable section
open Manifold Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Differentiate the inner commutator on an arbitrary number of original
tensor slots. The formula uses any smooth first-order parallel test sections. -/
theorem inner_third_commutator (g : SmoothRiemannianMetric I₄ M) {k : ℕ} (A : Field k)
    (x : M) (d : TangentSpace I₄ x) (U W : Vec) (V : Fin k → Vec)
    (hu : (LeviCivita g) U x d = 0) (hw : (LeviCivita g) W x d = 0)
    (hv : ∀ i, (LeviCivita g) (V i) x d = 0) :
    let D := metricNabla0S g A
    let B := metricNabla0S g (metricNabla0S g D) x
    let vs := fun i => V i x
    B (Fin.cons d (metricTraceInput (I := I₄) (U x) (W x) vs)) -
        B (Fin.cons d (metricTraceInput (I := I₄) (W x) (U x) vs)) =
      -(∑ i, (D x (Fin.cons d (Function.update vs i (curvatureSlot g U W (V i) x))) +
        A x (Function.update vs i ((LeviCivita g) (curvatureSlot g U W (V i)) x d)))) := by
  let D := metricNabla0S g A
  let B := metricNabla0S g D
  let prep (P Q : Vec) : Fin (k+2) → Vec := Fin.cases P (Fin.cases Q V)
  have heval (P Q : Vec) (y : M) : (fun i => prep P Q i y) =
      metricTraceInput (I := I₄) (P y) (Q y) (fun i => V i y) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  let F (P Q : Vec) (y : M) := B y (fun i => prep P Q i y)
  have hF (P Q : Vec) : MDifferentiableAt I₄ 𝓘(ℝ) (F P Q) x :=
    (tensor0SField_eval_smooth_slots_contMDiffAt B (prep P Q) x).mdifferentiableAt (by simp)
  let K (i : Fin k) := curvatureSlot g U W (V i)
  let G (i : Fin k) (y : M) := A y (Function.update (fun j => V j y) i (K i y))
  have hG (i : Fin k) : MDifferentiableAt I₄ 𝓘(ℝ) (G i) x := by
    let S := Function.update V i (K i)
    have he (y : M) : (fun j => S j y) = Function.update (fun j => V j y) i (K i y) := by
      funext j
      by_cases h : j = i
      · subst j
        simp [S]
      · simp [S,Function.update_of_ne h]
    simpa only [he] using
      (tensor0SField_eval_smooth_slots_contMDiffAt A S x).mdifferentiableAt (by simp)
  have eq : (fun y => F U W y - F W U y) = fun y => -(∑ i, G i y) := by
    funext y
    dsimp only [F, G]
    rw [heval, heval, metricNabla2_comm_apply]
    simp only [K, curvatureSlot_apply]
  have h := congrArg (fun u : M → ℝ => mvfderiv (I := I₄) u x d) eq
  change mvfderiv (I := I₄) (fun y => F U W y - F W U y) x d =
    mvfderiv (I := I₄) (fun y => -(∑ i, G i y)) x d at h
  have hsum : MDifferentiableAt I₄ 𝓘(ℝ) (fun y => ∑ i, G i y) x :=
    by
      rw [show (fun y => ∑ i, G i y) = ∑ i, G i from funext fun y => (Finset.sum_apply ..).symm]
      exact MDifferentiableAt.sum (fun i _ => hG i)
  rw [mvfderiv_sub_at d (hF U W) (hF W U), mvfderiv_neg_at d hsum,
    mvfderiv_finset_sum_apply_at Finset.univ G d (fun i _ => hG i)] at h
  have dp (P Q : Vec) (hp : (LeviCivita g) P x d = 0) (hq : (LeviCivita g) Q x d = 0) :
      mvfderiv (I := I₄) (F P Q) x d =
        metricNabla0S g B x (Fin.cons d
          (metricTraceInput (I := I₄) (P x) (Q x) (fun i => V i x))) := by
    rw [← heval]
    apply differential_tensor_component_parallel
    intro i
    cases i using Fin.cases with
    | zero => exact hp
    | succ i => cases i using Fin.cases with
      | zero => exact hq
      | succ i => exact hv i
  rw [dp U W hu hw, dp W U hw hu] at h
  dsimp only
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact differential_single_slot g A V i (K i) x d (fun j _ => hv j)

end BryantLaw
