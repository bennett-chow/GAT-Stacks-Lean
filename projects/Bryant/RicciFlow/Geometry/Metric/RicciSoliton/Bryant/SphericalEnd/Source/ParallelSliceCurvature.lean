/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.NullityFour
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentParallelSlices

/-! # Curvature nullity on the regular charts of a measured tangent slice -/
noncomputable section
open Set Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Curvature
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {E : ℝ}

/-- Every physical parallel height gives curvature nullity on the very same charts
on which its positive gradient norm is realized. -/
theorem IsRegularParallelHeight.curvature_nullity {v : F.Slice t → ℝ}
    (h : IsRegularParallelHeight F t E v) (φ : F.RegularChart)
    (ht : (t : ℝ) ∈ interior φ.times) (x : φ.Carrier) :
    let w := v ∘ φ.slice ⟨t, interior_subset ht⟩
    normGradSqFun (φ.metric t) w x = E ∧ ∀ a b : TangentSpace (𝓡 φ.dim) x,
      riemannOp (LeviCivita (φ.metric t)) x a b (gradFun (φ.metric t) w x) = 0 := by
  obtain ⟨hs, hh⟩ := h.2 φ ht
  refine ⟨(hh x).1, fun a b => riemannOp_grad_eq_zero_of_hess_eq_zero _ hs ?_ _ a b⟩
  intro y
  ext a b
  exact (hh y).2 a b

/-- On every four-dimensional regular chart, the squared norm of the whole
curvature is controlled by the Ricci energy, with its exact scalar correction. -/
theorem HasRegularParallelHeight.normSq_Rm_add_scalar_sq (h : HasRegularParallelHeight F t E)
    (hE : 0 < E) (φ : F.RegularChart) (ht : (t : ℝ) ∈ interior φ.times) (hd : φ.dim = 4)
    (x : φ.Carrier) :
    let g := φ.metric t
    Tensor0SBundle.normSq0S g x 4 (metricRm04At g x) + (metricScalarAt g x) ^ 2 =
      4 * Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨he, hn⟩ := hv.curvature_nullity φ ht x
  let w := v ∘ φ.slice ⟨t, interior_subset ht⟩
  apply normSq_Rm_add_scalar_sq_of_nonzero_nullity (φ.metric t)
    (by simpa using hd) x (gradFun (φ.metric t) w x) _ hn
  intro hz
  change (φ.metric t).inner x (gradFun (φ.metric t) w x) (gradFun (φ.metric t) w x) = E at he
  rw [hz, map_zero] at he
  exact hE.ne he

/-- A Ricci-flat regular point on a four-dimensional tangent slice carrying a
positive-energy parallel height is flat, even when the regular slice is incomplete. -/
theorem HasRegularParallelHeight.flat_of_ricciFlat (h : HasRegularParallelHeight F t E)
    (hE : 0 < E) (φ : F.RegularChart) (ht : (t : ℝ) ∈ interior φ.times) (hd : φ.dim = 4)
    (x : φ.Carrier) (hr : ∀ a b, ricciTensor (φ.metric t) x a b = 0) :
    metricRm04At (φ.metric t) x = 0 := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hs, hh⟩ := hv.2 φ ht
  apply metricRm04At_eq_zero_of_ricciFlat_affine_height (φ.metric t) (by simpa using hd) hs
    (fun y => ?_) x ((hh x).1.symm ▸ hE) hr
  ext a b
  exact (hh y).2 a b

end BryantBlueprint.SphericalEnd
