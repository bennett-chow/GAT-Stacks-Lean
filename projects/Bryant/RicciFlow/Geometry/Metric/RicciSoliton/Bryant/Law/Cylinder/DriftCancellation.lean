/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.WeightedCommutator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.WeightedBianchi

/-! # Cancellation of differentiated curvature with the soliton drift

In a frame parallel at the chosen point, the sum of the differentiated
curvature operators is the curvature operator with the gradient in its first
slot. This is the vector form of the weighted divergence identity. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Tensor.RicciIdentity DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- The weighted divergence of Riemann vanishes as a vector in its last
argument, with the derivative taken on actual first-order parallel extensions. -/
theorem curvatureSlot_weighted_divergence {c : ℝ} (hs : gradientRicciSoliton g p c)
    (x : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace I₄ x) :
    let F := parallelTestField g x
    (∑ i, (LeviCivita g) (curvatureSlot g (F (e i)) (F v) (F w)) x (e i)) =
      riemannOp (LeviCivita g) x (gradFun g p x) v w := by
  let F := parallelTestField g x
  let K (i : Fin 4) := (LeviCivita g) (curvatureSlot g (F (e i)) (F v) (F w)) x (e i)
  have hF (q : TangentSpace I₄ x) : F q x = q := (parallelTestField_spec g x q).1
  have hD (q d : TangentSpace I₄ x) : (LeviCivita g) (F q) x d = 0 :=
    congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L d)
      (parallelTestField_spec g x q).2
  apply tangentFlatLinear_injective g x
  ext z
  change g.inner x (∑ i, K i) z = g.inner x (riemannOp (LeviCivita g) x (gradFun g p x) v w) z
  rw [g.symm x _ z, g.symm x _ z, map_sum, ← metricRm04StandardAt_eq_inner_riemannOp]
  apply Eq.trans _ (gradientRicciSoliton_weighted_divergence_Rm hs x e he v w z)
  apply Finset.sum_congr rfl
  intro i _
  have hr := curvatureSlot_derivative_inner g (F (e i)) (F v) (F w) x (e i) z
    (hD _ _) (hD _ _) (hD _ _)
  rw [hF,hF,hF] at hr
  have ht : Fin.cons (e i) (vec4 (I := I₄) (e i) v w z) = vec5 (I := I₄) (e i) (e i) v w z := by
    funext j
    fin_cases j <;> rfl
  rw [ht] at hr
  exact hr

end BryantLaw
