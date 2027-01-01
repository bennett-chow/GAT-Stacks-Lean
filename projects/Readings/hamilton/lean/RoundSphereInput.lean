/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Module.Connected
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.MetricLeviCivitaReconcile
import DifferentialGeometry.Geometry.Curvature.MetricConditions
import DifferentialGeometry.Topology.ThreeManifold.Closed

noncomputable section

open Metric
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.ThreeManifold

namespace HamiltonPaperWitness

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev S := sphere (0 : V) 1
private instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp [V]⟩

/-- The actual Ricci tensor of the unit round sphere is twice its metric. -/
theorem round_three_ricci (x : S) (v w : TangentSpace (𝓡 3) x) :
    metricRicciAt (I := 𝓡 3) (M := S) (roundMetric (E := V) (n := 3)) x (vec2 v w) =
      2 * (roundMetric (E := V) (n := 3)).inner x v w := by
  let g := roundMetric (E := V) (n := 3)
  let covector : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := ((g.inner x).flip w).toLinearMap
  have hendo : ricciEndo g x v w =
      (g.inner x v w) • LinearMap.id - covector.smulRight v := by
    ext z
    change riemannOp (LeviCivita (I := 𝓡 3) g) x z v w =
      g.inner x v w • z - g.inner x z w • v
    exact round_riemann_one x z v w
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_apply, hendo, map_sub, map_smul,
    LinearMap.trace_id, LinearMap.trace_smulRight]
  change g.inner x v w * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) -
    g.inner x v w = 2 * g.inner x v w
  rw [finrank_euclideanSpace_fin]
  norm_num
  ring

/-- A concrete witness to both hypotheses of the paper's headline theorem. -/
theorem round_three_hamilton_input :
    isClosedThreeManifold (I := 𝓡 3) (M := S) ∧ admitsPositiveRicci (I := 𝓡 3) (M := S) := by
  have hfr : 1 < Module.finrank ℝ V := by simp [V]
  have hc : ConnectedSpace S :=
    { toPreconnectedSpace := Subtype.preconnectedSpace
        (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hfr) (0 : V) 1)
      toNonempty := (NormedSpace.sphere_nonempty (E := V)).2 (show (0 : ℝ) ≤ 1 by norm_num) |>.to_subtype }
  refine ⟨⟨inferInstance, hc, inferInstance, by simp⟩, roundMetric, ?_⟩
  intro x v hv
  rw [round_three_ricci]
  exact mul_pos (by norm_num) ((roundMetric (E := V) (n := 3)).pos x v hv)

end HamiltonPaperWitness
