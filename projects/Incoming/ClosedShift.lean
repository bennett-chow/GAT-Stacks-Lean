/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of smooth representatives of the initial class.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDcWedge
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.JPullbackSmooth

/-! # A change of potential preserves closed real (1,1)-forms -/

noncomputable section
open Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := V)

/-- Subtracting the complex Hessian of a smooth real function preserves
closedness and invariance under the complex structure. -/
theorem isClosedReal11_of_ddc_shift {A A' : Form E V 2} {a : C^∞⟮II, V; ℝ⟯}
    (hA : IsClosedReal11 A) (he : A = A' + manifoldDdc J a a.contMDiff) :
    IsClosedReal11 A' := by
  have hd := hA.1
  have hJ := jPullback_eq_self_of_isClosedReal11 jPullbackSmooth hA
  have hd₂ : exteriorDerivative (manifoldDdc J a a.contMDiff) = 0 := exteriorDerivative_sq _
  rw [he, exteriorDerivative_add, hd₂, add_zero] at hd
  rw [he, jPullback_add, jPullback_manifoldDdc] at hJ
  refine ⟨hd, ?_⟩
  intro x v w
  have hi := congrArg (fun B : Form E V 2 => B x ![v, w]) (add_right_cancel hJ)
  change A' x (fun i => J x (![v, w] i)) = A' x ![v, w] at hi
  have hv : (fun i => J x (![v, w] i)) = ![J x v, J x w] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at hi
  exact hi

end MMPCheck
end
