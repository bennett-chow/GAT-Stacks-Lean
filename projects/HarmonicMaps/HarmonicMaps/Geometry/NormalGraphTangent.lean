/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.QuadraticTaylor
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# quadratic distance to the actual tangent affine plane

The graph is defined on its entire open convex parameter set. The estimate
also applies to every subset of that graph, so ambient truncation discards
points without changing the Taylor bound. No projection onto another graph,
global image assertion, Hausdorff mass estimate or volume lower bound occurs.
-/

open Set Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance normalGraphTangentNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P := P.normedSpace

private theorem norm_coe_le_norm_add_orthogonal
    (P : Submodule ℝ E) (v : P) (w : Pᗮ) : ‖v‖ ≤ ‖(v : E) + (w : E)‖ := by
  have hi : inner ℝ (v : E) (w : E) = 0 :=
    P.inner_right_of_mem_orthogonal v.property w.property
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_real hi
  simp only [Submodule.norm_coe] at hh
  nlinarith [norm_nonneg v, norm_nonneg ((v : E) + (w : E)), sq_nonneg ‖w‖]

/-- The affine plane through a normal graph point whose direction is the
range of the actual derivative of its parametrization. -/
def normalGraphTangentPlane (P : Submodule ℝ E) (q : E) (g : P → Pᗮ) (v₀ : P) :
    AffineSubspace ℝ E :=
  AffineSubspace.mk' (q + (v₀ : E) + (g v₀ : E))
    (LinearMap.range
      (P.subtypeL + Pᗮ.subtypeL.comp (fderiv ℝ g v₀)).toLinearMap)

/-- The derivative used in the affine plane is the derivative of the actual
normal-graph parametrization, whenever the normal function is differentiable. -/
theorem hasFDerivAt_normalGraph (P : Submodule ℝ E) (q : E)
    {g : P → Pᗮ} {v₀ : P} (hg : DifferentiableAt ℝ g v₀) :
    HasFDerivAt (fun v : P => q + (v : E) + (g v : E))
      (P.subtypeL + Pᗮ.subtypeL.comp (fderiv ℝ g v₀)) v₀ := by
  exact (P.subtypeL.hasFDerivAt.const_add q).add
    (Pᗮ.subtypeL.hasFDerivAt.comp v₀ hg.hasFDerivAt)

/-- The tangent affine plane has the same dimension as the parameter plane.
Its horizontal coordinate makes its defining linear map injective. -/
theorem normalGraphTangentPlane_finrank (P : Submodule ℝ E) (q : E)
    (g : P → Pᗮ) (v₀ : P) :
    Module.finrank ℝ (P.normalGraphTangentPlane q g v₀).direction =
      Module.finrank ℝ P := by
  let A : P →L[ℝ] Pᗮ := fderiv ℝ g v₀
  let T : P →L[ℝ] E := P.subtypeL + Pᗮ.subtypeL.comp A
  have hinj : Function.Injective T := by
    intro v w hvw
    have hh : ‖v - w‖ ≤ ‖T (v - w)‖ :=
      norm_coe_le_norm_add_orthogonal P (v - w) (A (v - w))
    rw [map_sub, hvw, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  change Module.finrank ℝ (AffineSubspace.mk' _ (LinearMap.range T.toLinearMap)).direction = _
  rw [AffineSubspace.direction_mk']
  exact LinearMap.finrank_range_of_inj hinj

private theorem infDist_normalGraph_tangentPlane_le_remainder
    (P : Submodule ℝ E) (q : E) (g : P → Pᗮ) (v₀ v : P) :
    infDist (q + (v : E) + (g v : E)) (P.normalGraphTangentPlane q g v₀ : Set E) ≤
      ‖g v - g v₀ - fderiv ℝ g v₀ (v - v₀)‖ := by
  let A : P →L[ℝ] Pᗮ := fderiv ℝ g v₀
  let T : P →L[ℝ] E := P.subtypeL + Pᗮ.subtypeL.comp A
  let x : E := q + (v₀ : E) + (g v₀ : E)
  have hpoint : T (v - v₀) + x ∈ P.normalGraphTangentPlane q g v₀ := by
    change T (v - v₀) +ᵥ x ∈ AffineSubspace.mk' x (LinearMap.range T.toLinearMap)
    exact AffineSubspace.vadd_mem_mk' x ⟨v - v₀, rfl⟩
  apply (infDist_le_dist_of_mem hpoint).trans_eq
  rw [dist_eq_norm]
  change ‖q + (v : E) + (g v : E) - (T (v - v₀) + x)‖ =
    ‖((g v - g v₀ - A (v - v₀) : Pᗮ) : E)‖
  congr 1
  simp only [T, x, add_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Submodule.coe_sub]
  abel

/-- Quadratic distance from a C² normal graph to its actual affine tangent
plane. Both points may lie anywhere in the same open convex parameter domain. -/
theorem infDist_normalGraph_tangentPlane_le
    (P : Submodule ℝ E) (q : E) {g : P → Pᗮ} {U : Set P} {M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    {v₀ v : P} (hv₀ : v₀ ∈ U) (hv : v ∈ U) :
    infDist (q + (v : E) + (g v : E)) (P.normalGraphTangentPlane q g v₀ : Set E) ≤
      (M : ℝ) * dist (q + (v : E) + (g v : E))
        (q + (v₀ : E) + (g v₀ : E)) ^ 2 := by
  have hTaylor := hg.norm_sub_sub_fderiv_le_of_second_derivative_bound hU hUc hM hv₀ hv
  have hcoord : ‖v - v₀‖ ≤ dist (q + (v : E) + (g v : E))
      (q + (v₀ : E) + (g v₀ : E)) := by
    have hh := norm_coe_le_norm_add_orthogonal P (v - v₀) (g v - g v₀)
    rw [dist_eq_norm]
    have heq : q + (v : E) + (g v : E) - (q + (v₀ : E) + (g v₀ : E)) =
        ((v - v₀ : P) : E) + ((g v - g v₀ : Pᗮ) : E) := by
      simp only [Submodule.coe_sub]
      abel
    rw [heq]
    exact hh
  exact ((infDist_normalGraph_tangentPlane_le_remainder P q g v₀ v).trans hTaylor).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcoord 2) M.coe_nonneg)

/-- Restricting a graph to an arbitrary ambient set preserves its tangent
competitor bound. No closedness or contained-ball assumption is needed. -/
theorem infDist_normalGraph_tangentPlane_le_of_mem
    (P : Submodule ℝ E) (q : E) {g : P → Pᗮ} {U : Set P} {M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    {v₀ : P} (hv₀ : v₀ ∈ U) {T : Set E}
    (hT : T ⊆ (fun v : P => q + (v : E) + (g v : E)) '' U)
    {z : E} (hz : z ∈ T) :
    infDist z (P.normalGraphTangentPlane q g v₀ : Set E) ≤
      (M : ℝ) * dist z (q + (v₀ : E) + (g v₀ : E)) ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := hT hz
  exact P.infDist_normalGraph_tangentPlane_le q hg hU hUc hM hv₀ hv

end Submodule
