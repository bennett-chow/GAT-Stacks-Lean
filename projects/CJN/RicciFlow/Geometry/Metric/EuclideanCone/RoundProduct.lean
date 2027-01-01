/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.RoundSphere
import RicciFlow.Geometry.Metric.EuclideanCone.Product
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Pointed isometric identification of split cones with round transverse link. -/

noncomputable section

open WithLp

namespace Metric

namespace EuclideanCone

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- Relabeling link directions by an isometry extends across the cone vertex. -/
def congr (e : Y ≃ᵢ Z) : EuclideanCone Y ≃ᵢ EuclideanCone Z where
  toFun
    | vertex => vertex
    | ray r y => ray r (e y)
  invFun
    | vertex => vertex
    | ray r z => ray r (e.symm z)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    cases x <;> cases y <;> simp [dist_ray_ray, coneDistance, radius, e.dist_eq]

@[simp] theorem congr_vertex (e : Y ≃ᵢ Z) : congr e vertex = vertex := rfl

end EuclideanCone

namespace SplitCone

local notation "Euc" k => EuclideanSpace ℝ (Fin k)

private def joinAxes (k m : ℕ) : WithLp 2 ((Euc k) × (Euc m)) ≃ₗᵢ[ℝ] Euc (k + m) :=
  (((EuclideanSpace.basisFun (Fin k) ℝ).prod
    (EuclideanSpace.basisFun (Fin m) ℝ)).reindex finSumFinEquiv).repr

/-- ℝᵏ × C(Z) is based-isometric to ℝᵏ⁺ᵐ when Z has the angular metric of Sᵐ⁻¹. -/
def isometryEquivEuclideanOfRound {Z : Type*} [MetricSpace Z] (k m : ℕ)
    (e : Z ≃ᵢ AngularSphere (Euc m)) : SplitCone k Z ≃ᵢ Euc (k + m) :=
  (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _)
    ((EuclideanCone.congr e).trans EuclideanCone.roundIsometryEquiv)).trans
    (joinAxes k m).toIsometryEquiv

@[simp] theorem isometryEquivEuclideanOfRound_vertex {Z : Type*} [MetricSpace Z] (k m : ℕ)
    (e : Z ≃ᵢ AngularSphere (Euc m)) :
    isometryEquivEuclideanOfRound k m e vertex = 0 := by
  change joinAxes k m 0 = 0
  exact map_zero _

end SplitCone
end Metric
