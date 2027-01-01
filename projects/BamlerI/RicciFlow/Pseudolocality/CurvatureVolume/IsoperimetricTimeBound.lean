/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Closed
import RicciFlow.Pseudolocality.Theorems.Complete

/-!
# The time-curvature product used in Lu's unbounded-time branch

The completed independent isoperimetric theorem bounds the time-curvature
product at the same center, on any sufficiently short actual available slab.
Initial isoperimetry is explicit: deriving it from curvature and volume is
a separate static bridge, supplied by EuclideanStaticReduction. No curvature-volume
theorem or Bamler regularity theorem is used here.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry.Flow
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality

private theorem available_duration_parameter {T r e : ℝ}
    (hT : 0 < T) (hr : 0 < r) (he : 0 < e) (hshort : T ≤ (e * r) ^ 2) :
    0 < Real.sqrt T / r ∧ Real.sqrt T / r ≤ e ∧
      ((Real.sqrt T / r) * r) ^ 2 = T := by
  refine ⟨div_pos (Real.sqrt_pos.mpr hT) hr, ?_, ?_⟩
  · exact (div_le_iff₀ hr).mpr ((Real.sqrt_le_iff).mpr ⟨(mul_pos he hr).le, hshort⟩)
  · rw [div_mul_cancel₀ _ hr.ne', Real.sq_sqrt hT.le]

/-- The old closed theorem gives a universal time-curvature product bound at
the initial center, without requiring any continuation past the given duration. -/
theorem closed_time_curvature_bound_of_initial_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
        (p : M) (r T : ℝ), 0 < r → 0 < T → T ≤ (e * r) ^ 2 →
        IsRicciFlowOn g (Icc 0 T) → InitialGeometry (g 0) p r δ →
        ∀ t ∈ Ioc 0 T, t * curvatureNorm (g t) p ≤ a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := closed_pseudolocality_zero hn ha
  refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
  intro M _ _ _ _ _ _ g p r T hr hT hshort hg hi t ht
  obtain ⟨hε, hεe, hεsq⟩ := available_duration_parameter hT hr he hshort
  have heq := h M g p r (Real.sqrt T / r) hr hε hεe
    (by rwa [hεsq]) hi
  have hb := heq t (by rwa [hεsq]) p (by
    simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos he hr))
  have hh := (le_div_iff₀ ht.1).mp hb
  simpa only [mul_comm] using hh

/-- The same bounded-product input for complete flows, using the already
proved complete isoperimetric endpoint and its original global boundedness hypothesis. -/
theorem complete_time_curvature_bound_of_initial_isoperimetry
    {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∃ δ e : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < e ∧ e ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
        (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
        (p : M) (r T : ℝ), 0 < r → 0 < T → T ≤ (e * r) ^ 2 →
        IsRicciFlowOn g (Icc 0 T) →
        (∀ t ∈ Icc 0 T, RiemannianMetricComplete (g t)) →
        UniformCurvatureBound g (Icc 0 T) → InitialGeometry (g 0) p r δ →
        ∀ t ∈ Ioc 0 T, t * curvatureNorm (g t) p ≤ a := by
  obtain ⟨δ, e, hδ, hδ1, he, he1, h⟩ := complete_pseudolocality_zero hn ha
  refine ⟨δ, e, hδ, hδ1, he, he1, ?_⟩
  intro M _ _ _ _ _ _ g p r T hr hT hshort hg hc hb hi t ht
  obtain ⟨hε, hεe, hεsq⟩ := available_duration_parameter hT hr he hshort
  have heq := h M g p r (Real.sqrt T / r) hr hε hεe
    (by rwa [hεsq]) (by rwa [hεsq]) (by rwa [hεsq]) hi
  have hbound := heq t (by rwa [hεsq]) p (by
    simp only [riemannianBallOf, mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (mul_pos he hr))
  have hh := (le_div_iff₀ ht.1).mp hbound
  simpa only [mul_comm] using hh

end RicciFlow.Pseudolocality
