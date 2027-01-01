/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Compact
import RicciFlow.Geometry.Metric.EuclideanCone.Dilation
import RicciFlow.Geometry.Metric.TangentCone
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Products of Euclidean axes with metric cones, based at a vertex. -/

noncomputable section

open Set Filter WithLp
open scoped Topology

namespace Metric

/-- The metric product in Cheeger–Naber Definition 2.4 uses squared Euclidean product distance. -/
abbrev SplitCone (k : ℕ) (Z : Type*) := WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanCone Z)

namespace SplitCone

variable {k : ℕ} {Z : Type*}

/-- The model vertex. Translations along the Euclidean factor give the other vertices. -/
def vertex : SplitCone k Z := toLp 2 (0, EuclideanCone.vertex)

/-- Homothetic dilation about the model vertex. -/
def dilate (c : ℝ) (hc : 0 < c) (x : SplitCone k Z) : SplitCone k Z :=
  toLp 2 (c • x.fst, EuclideanCone.dilate c hc x.snd)

@[simp] theorem dilate_vertex (c : ℝ) (hc : 0 < c) :
    dilate c hc (vertex : SplitCone k Z) = vertex := by simp [dilate, vertex]

theorem surjective_dilate (c : ℝ) (hc : 0 < c) :
    Function.Surjective (dilate c hc (k := k) (Z := Z)) := by
  intro x
  obtain ⟨w, hw⟩ := (EuclideanCone.bijective_dilate c hc).surjective x.snd
  refine ⟨toLp 2 (c⁻¹ • x.fst, w), ?_⟩
  apply WithLp.ofLp_injective
  exact Prod.ext (by simp [dilate, smul_smul, hc.ne']) hw

variable [MetricSpace Z]

theorem dist_vertex_sq (x : SplitCone k Z) :
    dist x vertex ^ 2 = ‖x.fst‖ ^ 2 + x.snd.radius ^ 2 := by
  rw [prod_dist_sq_eq_of_L2]
  simp [vertex]

theorem dist_dilate (c : ℝ) (hc : 0 < c) (x y : SplitCone k Z) :
    dist (dilate c hc x) (dilate c hc y) = c * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)).mp
  rw [mul_pow, prod_dist_sq_eq_of_L2, prod_dist_sq_eq_of_L2]
  change dist (c • x.fst) (c • y.fst) ^ 2 +
    dist (EuclideanCone.dilate c hc x.snd) (EuclideanCone.dilate c hc y.snd) ^ 2 = _
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, EuclideanCone.dist_dilate]
  ring

/-- Every sequence of basepoint rescalings of the model itself has the same pointed limit. -/
theorem tendstoPointedGromovHausdorff_dilations (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) :
    @TendstoPointedGromovHausdorff (fun _ => SplitCone k Z)
      (fun i => (inferInstance : PseudoMetricSpace (SplitCone k Z)).rescale (c i) (hc i))
      (fun _ => vertex) (SplitCone k Z) inferInstance vertex := by
  apply @tendstoPointedGromovHausdorff_of_isometries (fun _ => SplitCone k Z)
    (fun i => (inferInstance : PseudoMetricSpace (SplitCone k Z)).rescale (c i) (hc i))
    (fun _ => vertex) (SplitCone k Z) inferInstance vertex (fun i => dilate (c i) (hc i))
  · intro i
    apply (@isometry_iff_dist_eq _ _
      ((inferInstance : PseudoMetricSpace (SplitCone k Z)).rescale (c i) (hc i))
      inferInstance _).mpr
    exact dist_dilate (c i) (hc i)
  · exact fun i => dilate_vertex (c i) (hc i)
  · exact fun i => surjective_dilate (c i) (hc i)

theorem isTangentCone_vertex : IsTangentCone (vertex : SplitCone k Z) (vertex : SplitCone k Z) := by
  refine ⟨fun i => 1 / ((i : ℝ) + 1), fun i => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact tendstoPointedGromovHausdorff_dilations _ (fun i => by positivity)

end SplitCone
end Metric
