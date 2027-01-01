/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNormalizedCoordinateCoefficients

/-! # A normalized product metric supplies one universal local box budget -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A relative neighborhood in an actual open product-chart image contains
one closed physical time-space box. The box precedes every later smoothing
tolerance. -/
theorem exists_product_box_in_open_subtype_neighborhood
    {V : Type*} [NormedAddCommGroup V]
    (U : TopologicalSpace.Opens (ℝ × V)) (z : U) (s : Set U) (hs : s ∈ 𝓝 z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Icc (z.val.1-ε) (z.val.1+ε) ×ˢ Metric.closedBall z.val.2 ε,
      ∃ hq : q ∈ U, (⟨q,hq⟩ : U) ∈ s := by
  have hm : Subtype.val '' s ∈ Filter.map (Subtype.val : U → ℝ × V) (𝓝 z) :=
    Filter.image_mem_map hs
  rw [map_nhds_subtype_coe_eq_nhds z.property (U.isOpen.mem_nhds z.property)] at hm
  obtain ⟨η,positive,small⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨η/2,by positivity,?_⟩
  intro q hq
  have time : dist q.1 z.val.1 ≤ η/2 := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
  have space : dist q.2 z.val.2 ≤ η/2 := hq.2
  have inside : q ∈ Metric.ball z.val η := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact (max_le time space).trans_lt (by linarith)
  rcases small inside with ⟨⟨w,hw⟩,member,equal⟩
  cases equal
  exact ⟨hw,member⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The box size depends on its center, but the two metric comparison
constants do not. Closed boxes may therefore be chosen before any smoothing
accuracy. No inner-product norm on the product model is assumed. -/
theorem exists_normalized_product_metric_box
    (B : (ℝ × V) → (ℝ × V) →L[ℝ] (ℝ × V) →L[ℝ] ℝ)
    {O : Set (ℝ × V)} (openO : IsOpen O) (smooth : ContinuousOn B O)
    (p : ℝ × V) (hp : p ∈ O)
    (center : ∀ v : ℝ × V, ‖v‖^2 ≤ B p v v ∧ B p v v ≤ 2 * ‖v‖^2) :
    ∃ d : ℝ, 0 < d ∧
      Icc (p.1-d) (p.1+d) ×ˢ Metric.closedBall p.2 d ⊆ O ∧
      ∀ q ∈ Icc (p.1-d) (p.1+d) ×ˢ Metric.closedBall p.2 d,
        ∀ v : ℝ × V, ‖v‖/2 ≤ Real.sqrt (B q v v) ∧
          Real.sqrt (B q v v) ≤ 2*‖v‖ := by
  have bounds := eventually_normalized_metric_coefficient_bounds B p
    (smooth.continuousAt (openO.mem_nhds hp)) center
  obtain ⟨ε, positive, small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (openO.mem_nhds hp) bounds)
  have inside (q : ℝ × V)
      (hq : q ∈ Icc (p.1-ε/2) (p.1+ε/2) ×ˢ Metric.closedBall p.2 (ε/2)) :
      q ∈ Metric.ball p ε := by
    have time : dist q.1 p.1 ≤ ε/2 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hq.1.1,hq.1.2]
    have space : dist q.2 p.2 ≤ ε/2 := hq.2
    rw [Metric.mem_ball, Prod.dist_eq]
    exact lt_of_le_of_lt (max_le time space) (by linarith)
  refine ⟨ε/2, by positivity, ?_, ?_⟩
  · intro q hq
    exact (small (inside q hq)).1
  · intro q hq
    exact (small (inside q hq)).2
end RicciFlow.VolumeDichotomy
