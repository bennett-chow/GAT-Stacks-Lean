/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ContractionJets

/-! # Tensor form of the soliton stability reaction

The two raising operations in the curvature reaction are metric traces of
a tensor product. Expressing the right-hand side as an equality of smooth
tensor fields allows it to be differentiated to arbitrary order. -/

noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

private def reactionPermutation : Fin (4 + 2) ≃ Fin ((2 + 2) + 2) where
  toFun := ![4,2,0,5,3,1]
  invFun := ![2,5,1,4,0,3]
  left_inv := by decide
  right_inv := by decide

/-- The smooth right-hand side of the steady stability equation. -/
def stabilityReaction (g : SmoothRiemannianMetric I₄ M) (A : Field 2) : Field 2 :=
  (-2 : ℝ) • doubleContract g reactionPermutation (metricRm04 g) A

/-- The original frame formulation and the contracted tensor field give equal values. -/
theorem stabilityReaction_frame (A : Field 2) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (u v : TangentSpace I₄ x) :
    stabilityReaction g A x (vec2 (I := I₄) u v) = -2 *
      ∑ i, ∑ j, metricRm04StandardAt g x u (e i) (e j) v * A x (vec2 (I := I₄) (e i) (e j)) := by
  change -2 * (doubleContract g reactionPermutation (metricRm04 g) A x (vec2 u v)) = _
  rw [doubleContract_frame g _ _ _ x e he]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let V := (metricTraceInput (I := I₄) (e j) (e j)
    (metricTraceInput (I := I₄) (e i) (e i) (vec2 (I := I₄) u v))) ∘ reactionPermutation
  have h1 : V ∘ Fin.castAdd 2 = vec4 (I := I₄) u (e i) (e j) v := by
    funext a
    fin_cases a <;> rfl
  have h2 : V ∘ Fin.natAdd 4 = vec2 (I := I₄) (e i) (e j) := by
    funext a
    fin_cases a <;> rfl
  change metricRm04 g x (V ∘ Fin.castAdd 2) * A x (V ∘ Fin.natAdd 4) = _
  rw [h1,h2,metricRm04_apply,metricRm04StandardAt_apply]

/-- A stable tensor satisfies an equality of global smooth tensor fields. -/
theorem weightedRoughField_eq_reaction {A : Field 2} (hA : SteadyStabilityEquation g p A) :
    weightedRoughField g p A = stabilityReaction g A := by
  apply DFunLike.ext _ _ fun x => ?_
  apply ContinuousMultilinearMap.ext
  intro vs
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have hv : vec2 (I := I₄) (vs 0) (vs 1) = vs := by funext i; fin_cases i <;> rfl
  rw [← hv,weightedRoughField_apply]
  exact (hA x e he (vs 0) (vs 1)).trans (stabilityReaction_frame A x e he (vs 0) (vs 1)).symm

end BryantLaw
