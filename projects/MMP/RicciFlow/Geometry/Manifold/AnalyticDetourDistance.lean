/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Analytic.ZeroSetDetour
import DifferentialGeometry.Geometry.Metric.ConvexChartDistance

/-!
# Intrinsic distance bounds through analytic complements

Short avoiding segments and a bound on the actual manifold derivative give a
bound for the native Riemannian extended distance. The target tangent enorms
and the original domain norm are retained. This is a local chart statement;
it does not construct the charts or prove global length removal by itself.
-/

open Set Filter Manifold
open scoped Topology ENNReal NNReal ContDiff

namespace Manifold

variable {E F V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, ENorm (TangentSpace I x)]
  [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]

/-- A differential bound on the complement of common analytic zeros controls the native
Riemannian distance of its image, with no loss in the bound from avoiding the zeros. -/
theorem riemannianEDist_le_mul_edist_avoiding_analytic_zeros
    {ι : Type*} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (f : ι → E → F) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    {φ : E → M} {C : ℝ≥0}
    (hφ : ContMDiffOn 𝓘(ℝ, E) I 1 φ (U \ {w | ∀ i, f i w = 0}))
    (hC : ∀ p ∈ U \ {w | ∀ i, f i w = 0}, ∀ v : E,
      ‖mfderiv 𝓘(ℝ, E) I φ p v‖ₑ ≤ (C : ℝ≥0∞) * ‖v‖ₑ)
    {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (hna : ∃ i, f i a ≠ 0) (hnb : ∃ i, f i b ≠ 0) :
    riemannianEDist I (φ a) (φ b) ≤ (C : ℝ≥0∞) * edist a b := by
  classical
  have hO : IsOpen (U \ {w | ∀ i, f i w = 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := not_forall.mp hx.2
    have hc := ((hf i).continuousOn x hx.1).continuousAt (hU.mem_nhds hx.1)
    filter_upwards [hU.mem_nhds hx.1, hc.eventually (isOpen_ne.mem_nhds hi)] with y hy hy'
    exact ⟨hy, fun h ↦ hy' (h i)⟩
  have hbound (ε : ℝ) (hε : 0 < ε) :
      riemannianEDist I (φ a) (φ b) ≤ ENNReal.ofReal ((C : ℝ) * (dist a b + ε)) := by
    obtain ⟨z, _, hleft, hright, hlen⟩ :=
      Complex.exists_segment_detour_avoiding_analytic_zeros hU hconv f hf ha hb hna hnb hε
    have hl := riemannianEDist_le_mul_edist_of_convex hO hφ hleft (convex_segment a z)
      (fun p hp ↦ hC p (hleft hp)) (left_mem_segment ℝ a z) (right_mem_segment ℝ a z)
    have hr := riemannianEDist_le_mul_edist_of_convex hO hφ hright (convex_segment z b)
      (fun p hp ↦ hC p (hright hp)) (left_mem_segment ℝ z b) (right_mem_segment ℝ z b)
    calc
      riemannianEDist I (φ a) (φ b) ≤
          riemannianEDist I (φ a) (φ z) + riemannianEDist I (φ z) (φ b) :=
        riemannianEDist_triangle
      _ ≤ (C : ℝ≥0∞) * edist a z + (C : ℝ≥0∞) * edist z b := add_le_add hl hr
      _ = ENNReal.ofReal ((C : ℝ) * (dist a z + dist z b)) := by
        rw [edist_dist, edist_dist, ← mul_add, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
          ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal ((C : ℝ) * (dist a b + ε)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlen.le C.coe_nonneg)
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((C : ℝ) * (dist a b + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((C : ℝ) * dist a b))) := by
    have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal ((C : ℝ) * (dist a b + ε))) := by
      exact ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.add continuous_id))
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← edist_dist] using h

end Manifold
