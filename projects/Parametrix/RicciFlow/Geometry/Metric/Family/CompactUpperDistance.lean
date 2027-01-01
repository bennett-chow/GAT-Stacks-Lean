/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactDistanceComparison

/-! # Uniform upper metric and distance comparison on a compact slab -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M]

/-- Compact reference-unit tangent geometry produces one upper quadratic
bound for the whole actual locally smooth metric family. Empty time sets
and zero-dimensional tangent spaces are allowed. -/
theorem LocallySmoothOn.exists_uniform_metric_upper
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M) :
    ∃ C > 0, ∀ t ∈ J, ∀ x : M, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ C * q.inner x v v := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let U : Set (MetricUnitTangent q) := {p | MetricUnitTangent.base p ∈ (univ : Set M)}
  let B : Set (J × MetricUnitTangent q) := univ ×ˢ U
  let F := metricUnitTimeSlabRefQuad g J q
  have hF : Continuous F := metricUnitTimeSlabRefQuad_cont_of_bundle g J q
    hg.continuous_metricTimeBundleQuad
  have hB : IsCompact B := isCompact_univ.prod (metricUnitOn_compact q isCompact_univ)
  obtain ⟨D, hD⟩ := hB.bddAbove_image hF.continuousOn
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, mul_zero, le_refl]
  let s := Real.sqrt (q.inner x v v)
  have hs : 0 < s := Real.sqrt_pos.mpr (q.pos x v hv)
  have hss : s * s = q.inner x v v := by
    simpa only [s, sq] using Real.sq_sqrt (q.pos x v hv).le
  have hunit : q.inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp [hs.ne']
  let p : MetricUnitTangent q := ⟨(⟨x, s⁻¹ • v⟩ : TangentBundle I M), hunit⟩
  have hp : ((⟨t, ht⟩ : J), p) ∈ B := ⟨mem_univ _, mem_univ _⟩
  have hh : F ((⟨t, ht⟩ : J), p) ≤ max D 1 :=
    (hD (mem_image_of_mem F hp)).trans (le_max_left _ _)
  change (g t).inner x (s⁻¹ • v) (s⁻¹ • v) ≤ max D 1 at hh
  rw [metric_smul2] at hh
  have hm := mul_le_mul_of_nonneg_right hh (mul_self_nonneg s)
  have he : (s⁻¹ * s⁻¹ * (g t).inner x v v) * (s * s) = (g t).inner x v v := by
    field_simp [hs.ne']
  rwa [he, hss] at hm

variable [PreconnectedSpace M]

/-- The same compact family admits the reverse squared-distance comparison:
every slice distance is controlled by one fixed reference distance. -/
theorem LocallySmoothOn.exists_slice_sq_distance_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M) :
    ∃ C > 0, ∀ t ∈ J, ∀ x y : M,
      (riemannianEDistOf (g t) x y).toReal ^ 2 ≤
        C * (riemannianEDistOf q x y).toReal ^ 2 := by
  obtain ⟨C, hC, hquad⟩ := hg.exists_uniform_metric_upper hJ q
  refine ⟨C, hC, fun t ht x y => ?_⟩
  have he := edistOf_le_of_quad q (g t) hC (hquad t ht) x y
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top q x y)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [mul_pow, Real.sq_sqrt hC.le] at hs
  exact hs

end RicciFlow.Geometry.Metric.Family
