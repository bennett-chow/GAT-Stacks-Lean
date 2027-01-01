/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted parametrization of nearly minimizing intrinsic paths.
-/
import RicciFlow.Analysis.Metric.LocalSlope
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! # Short curves for an intrinsic Riemannian distance

Choose a path with length close to the distance. The variation up to each
point of the path gives a continuous parameter. Times with the same parameter
give the same point, so any choice of a time at each level works.
-/

noncomputable section
open Set Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace MMPCheck

private theorem variation_parameter {Y : Type*} [PseudoMetricSpace Y] [T0Space Y]
    (c : ℝ → Y) (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hv : BoundedVariationOn c (Icc (0 : ℝ) 1)) :
    ∃ (T : ℝ) (γ : ℝ → Y), 0 ≤ T ∧ T = (eVariationOn c (Icc (0 : ℝ) 1)).toReal ∧
      LipschitzWith 1 γ ∧ γ 0 = c 0 ∧ γ T = c 1 := by
  let S := Icc (0 : ℝ) 1
  let L := variationOnFromTo c S 0
  have h0 : (0 : ℝ) ∈ S := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ S := right_mem_Icc.mpr zero_le_one
  have hz : L 0 = 0 := variationOnFromTo.self c S 0
  have hT : 0 ≤ L 1 := variationOnFromTo.nonneg_of_le c S zero_le_one
  have hL : ContinuousOn L S := fun x hx =>
    (hv.continuousWithinAt_variationOnFromTo_iff h0 hx).mpr (hc x hx)
  have hl := hv.locallyBoundedVariationOn
  have bound (u v : ℝ) (hu : u ∈ S) (hv' : v ∈ S) (huv : u ≤ v) :
      dist (c u) (c v) ≤ dist (L u) (L v) := by
    rw [dist_comm (L u), Real.dist_eq]
    refine le_trans ?_ (le_abs_self (L v - L u))
    unfold L
    rw [variationOnFromTo.sub_right hl h0 hv' hu, variationOnFromTo.eq_of_le c S huv,
      dist_edist]
    exact ENNReal.toReal_mono (hl u v hu hv')
      (eVariationOn.edist_le c ⟨hu, le_rfl, huv⟩ ⟨hv', huv, le_rfl⟩)
  have estimate (u v : ℝ) (hu : u ∈ S) (hv' : v ∈ S) :
      dist (c u) (c v) ≤ dist (L u) (L v) := by
    rcases le_total u v with h | h
    · exact bound u v hu hv' h
    rw [dist_comm (c u), dist_comm (L u)]
    exact bound v u hv' hu h
  let projectTime := projIcc 0 (L 1) hT
  have hex (t : ℝ) : ∃ u ∈ S, L u = (projectTime t : ℝ) := by
    apply intermediate_value_Icc zero_le_one hL
    rw [hz]
    exact (projectTime t).property
  choose u hu he using hex
  have same (t v : ℝ) (hv' : v ∈ S) (h : (projectTime t : ℝ) = L v) : c (u t) = c v := by
    have hd := estimate (u t) v (hu t) hv'
    rw [he, h, dist_self] at hd
    exact (Metric.inseparable_iff.mpr (le_antisymm hd dist_nonneg)).eq
  refine ⟨L 1, c ∘ u, hT, ?_, ?_, same 0 0 h0 ?_, same (L 1) 1 h1 ?_⟩
  · unfold L S
    rw [variationOnFromTo.eq_of_le c (Icc (0 : ℝ) 1) zero_le_one, inter_self]
  · apply LipschitzWith.of_dist_le_mul
    intro t s
    have hd := estimate (u t) (u s) (hu t) (hu s)
    rw [he, he] at hd
    exact hd.trans ((LipschitzWith.projIcc hT).dist_le_mul t s)
  · simp [projectTime, hz]
  · simp [projectTime]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Labels realizing the intrinsic distance allow arbitrarily
short excess in travel time along continuous curves in the original manifold. -/
theorem intrinsic_curves {F U X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℝ, F) ∞ U] [T2Space U] [ConnectedSpace U] [MetricSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (a : U → X)
    (ha : ∀ x y, dist (a x) (a y) = (riemannianEDistOf g x y).toReal) :
    Metric.HasShortCurves a := by
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : PseudoMetricSpace U := g.toPseudoMetricSpace
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, F) : U → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : U → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hdist (x y : U) : dist (a x) (a y) = dist x y := by
    rw [ha, dist_edist, g.toPseudoMetricSpace_edist]
  intro x y ε hε
  have hpos := add_pos_of_nonneg_of_pos (dist_nonneg (x := x) (y := y)) hε
  have hr : riemannianEDist 𝓘(ℝ, F) x y < ENNReal.ofReal (dist x y + ε) := by
    change edist x y < _
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨c, hx, hy, hc, hlen⟩ := exists_lt_of_riemannianEDist_lt hr
  have hvar : eVariationOn c (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (dist x y + ε) :=
    (Geometry.riemannianCurveVariation_le_pathELength g hc).trans hlen.le
  obtain ⟨T, γ, ht, he, hγ, hstart, hend⟩ := variation_parameter c hc.continuousOn
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar)
  refine ⟨T, γ, ht, ?_, hγ.continuous, ?_, hstart.trans hx, hend.trans hy⟩
  · rw [hdist, he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar).trans_eq
      (ENNReal.toReal_ofReal hpos.le)
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Function.comp_apply, Function.comp_apply, hdist]
    exact hγ.dist_le_mul s t

end MMPCheck
end
