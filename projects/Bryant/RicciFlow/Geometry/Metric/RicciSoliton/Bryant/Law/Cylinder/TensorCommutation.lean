/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Stability
import DifferentialGeometry.Geometry.Connection.NormalSection
import DifferentialGeometry.Geometry.Connection.RicciIdentity.Tensor0S.Realization

/-! # Covariant derivatives at the center of a normal frame

We differentiate tensor identities using smooth test sections that are parallel
to first order at the evaluation point. Only their value and first covariant
derivative enter the resulting formula. -/

noncomputable section
open Bundle Manifold Filter Set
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
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- Evaluate the differential of a scalar component on arbitrary smooth slots. -/
theorem differential_tensor_component (g : SmoothRiemannianMetric I₄ M) {k : ℕ}
    (A : Field k) (V : Fin k → Vec) (x : M) (d : TangentSpace I₄ x) :
    mvfderiv (I := I₄) (fun y => A y (fun j => V j y)) x d =
      metricNabla0S g A x (Fin.cons d (fun j => V j x)) +
      ∑ j, A x (Function.update (fun i => V i x) j ((LeviCivita g) (V j) x d)) := by
  have h : Nabla0SSectionRealizes (I := I₄) k (LeviCivita g) A (metricNabla0S g A) :=
    fun y X slots => totalNabla0SFun_apply_section k (LeviCivita g) X A y slots
  have he := h.eval_point_vector_smooth_slots (x := x) d V
  linarith only [he]

/-- When all slots are parallel to first order, their ordinary scalar derivative
evaluates precisely the covariant derivative of the tensor. -/
theorem differential_tensor_component_parallel (g : SmoothRiemannianMetric I₄ M) {k : ℕ}
    (A : Field k) (V : Fin k → Vec) (x : M) (d : TangentSpace I₄ x)
    (hV : ∀ i, (LeviCivita g) (V i) x d = 0) :
    mvfderiv (I := I₄) (fun y => A y (fun j => V j y)) x d =
      metricNabla0S g A x (Fin.cons d (fun j => V j x)) := by
  rw [differential_tensor_component g]
  have hz (i : Fin k) : A x (Function.update (fun j => V j x) i
      ((LeviCivita g) (V i) x d)) = 0 := by
    apply (A x).map_coord_zero i
    simp [hV]
  simp [hz]

/-- A smooth extension with prescribed value and vanishing first derivative
in all directions, supplied by the pinned normal-section construction. -/
def parallelTestField (g : SmoothRiemannianMetric I₄ M) (x : M) (v : TangentSpace I₄ x) : Vec :=
  (exists_section_with_value_and_covariantDerivative_zero (LeviCivita g) x v).choose

theorem parallelTestField_spec (g : SmoothRiemannianMetric I₄ M) (x : M) (v : TangentSpace I₄ x) :
    parallelTestField g x v x = v ∧ (LeviCivita g) (parallelTestField g x v) x = 0 :=
  (exists_section_with_value_and_covariantDerivative_zero (LeviCivita g) x v).choose_spec

end BryantLaw
