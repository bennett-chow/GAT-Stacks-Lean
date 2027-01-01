/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalClockLie

/-! # Lie derivative of a two-tensor under Euclidean dilation

On Euclidean coordinates the Lie derivative in the Euler direction is the
directional derivative of a two-slot component plus twice that component.
The formula is valid for every smooth Riemannian metric on the coordinate
domain, since the two Christoffel-symbol corrections cancel by torsion freeness.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [CompleteSpace E]
local notation "Iₑ" => 𝓘(ℝ, E)
local notation "Metric" => SmoothRiemannianMetric Iₑ E
local notation "Two" => Tensor0SField (I := Iₑ) (M := E) (n := ∞) 2
local notation "Vec" => ContMDiffSection Iₑ E ∞ (TangentSpace Iₑ : E → Type _)

/-- The radial vector field generating Euclidean dilations. -/
def euclideanEuler : Vec :=
  ⟨fun x => x, (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_id⟩

private def constVec (v : E) : Vec :=
  ⟨fun _ => v, (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const⟩

private theorem euler_torsion (g : Metric) (x v : E) :
    LeviCivita g euclideanEuler x v = LeviCivita g (constVec v) x x + constVec v x := by
  have h := (_root_.CovariantDerivative.torsion_eq_zero_iff (cov := LeviCivita g)).mp
    (LeviCivita_torsion_eq_zero g)
    ((constVec v).mdifferentiableAt (x := x)) (euclideanEuler.mdifferentiableAt (x := x))
  have hb : VectorField.mlieBracket Iₑ (constVec v) euclideanEuler x = v := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : E => v) id univ x = v
    rw [VectorField.lieBracketWithin_univ]
    change fderiv ℝ id x v - fderiv ℝ (fun _ : E => v) x x = v
    simp
  rw [hb] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm ..)

omit [CompleteSpace E] in
theorem tensorComponent_contDiff (A : Two) (u v : E) :
    ContDiff ℝ ∞ (fun x : E => A x (vec2 (I := Iₑ) u v)) := by
  let V : Fin 2 → Vec := ![constVec u, constVec v]
  have h : ContMDiff Iₑ 𝓘(ℝ) ∞ (fun x : E => A x (fun i => V i x)) :=
    fun x => tensor0SField_eval_smooth_slots_contMDiffAt A V x
  have he (y : E) : (fun i => V i y) = vec2 (I := Iₑ) (x := y) u v := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using h.contDiff

set_option backward.isDefEq.respectTransparency false in
theorem tensorLieAlong_euler (g : Metric) (A : Two) (x u v : E) :
    tensorLieAlong g A euclideanEuler x u v =
      fderiv ℝ (fun y : E => A y (vec2 (I := Iₑ) u v)) x x +
        2 * A x (vec2 (I := Iₑ) u v) := by
  let V : Fin 2 → Vec := ![constVec u, constVec v]
  have h := covStep_eval_smooth_slots g 2 A euclideanEuler V x
  have h₀ : Function.update (fun i => V i x) 0 (LeviCivita g (V 0) x (euclideanEuler x)) =
      vec2 (I := Iₑ) (LeviCivita g (constVec u) x x) v := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Function.update (fun i => V i x) 1 (LeviCivita g (V 1) x (euclideanEuler x)) =
      vec2 (I := Iₑ) u (LeviCivita g (constVec v) x x) := by
    funext i
    fin_cases i <;> rfl
  have he (y : E) : (fun i => V i y) = vec2 (I := Iₑ) (x := y) u v := by
    funext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_two, ← LeviCivita_eq_leviCivitaConnectionOfMetric, h₀, h₁,
    mvfderiv_eq_fderiv] at h
  simp only [he] at h
  change covStep g 2 A x (Fin.cons x (vec2 (I := Iₑ) u v)) =
    fderiv ℝ (fun y : E => A y (vec2 (I := Iₑ) u v)) x x - _ at h
  unfold tensorLieAlong
  change covStep g 2 A x (Fin.cons x (vec2 (I := Iₑ) u v)) + _ + _ = _
  rw [h, euler_torsion, euler_torsion, ← tensorLeftSlot_apply (A x) (_ + _) v, map_add,
    ← tensorRightSlot_apply (A x) u (_ + _), map_add]
  simp only [tensorLeftSlot_apply, tensorRightSlot_apply]
  change _ - (_ + _) + (_ + A x (vec2 (I := Iₑ) u v)) +
    (_ + A x (vec2 (I := Iₑ) u v)) = _
  ring

end BryantLaw
