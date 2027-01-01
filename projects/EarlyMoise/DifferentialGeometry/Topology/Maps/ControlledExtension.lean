import Mathlib.Topology.MetricSpace.HausdorffDistance

open scoped Topology

namespace DifferentialGeometry.Topology

theorem continuous_of_continuousOn_of_dist_le
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {s : Set X} {f g : X → Y} {b : X → ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) (hg : Continuous g)
    (hfg : Set.EqOn f g sᶜ) (hb : Continuous b)
    (hbzero : Set.EqOn b 0 sᶜ) (hbound : ∀ x, dist (f x) (g x) ≤ b x) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s
  · exact (hf x hx).continuousAt (hs.mem_nhds hx)
  · have hb0 : Filter.Tendsto b (𝓝 x) (𝓝 0) := by
      simpa only [hbzero hx, Pi.zero_apply] using hb.tendsto x
    have hd : Filter.Tendsto (fun y => dist (g y) (f y)) (𝓝 x) (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun y => by simpa only [dist_comm] using hbound y) hb0
    simpa only [ContinuousAt, hfg hx] using (hg.tendsto x).congr_dist hd

theorem continuous_of_continuousOn_of_dist_le_mul_infDist_compl
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {f g : X → Y} {C : ℝ}
    (hs : IsOpen s) (hf : ContinuousOn f s) (hg : Continuous g)
    (hfg : Set.EqOn f g sᶜ)
    (hbound : ∀ x ∈ s, dist (f x) (g x) ≤ C * Metric.infDist x sᶜ) :
    Continuous f := by
  apply continuous_of_continuousOn_of_dist_le (b := fun x => C * Metric.infDist x sᶜ)
    hs hf hg hfg
    (continuous_const.mul (Metric.continuous_infDist_pt sᶜ))
  · intro x hx
    simp only [Metric.infDist_zero_of_mem hx, mul_zero, Pi.zero_apply]
  · intro x
    by_cases hx : x ∈ s
    · exact hbound x hx
    · simp only [hfg hx, dist_self,
        Metric.infDist_zero_of_mem (show x ∈ sᶜ from hx), mul_zero, le_refl]

end DifferentialGeometry.Topology
