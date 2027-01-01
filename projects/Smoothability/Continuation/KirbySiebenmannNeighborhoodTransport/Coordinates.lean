import Smoothability.Topology.MicrobundleChartTransition

/-! Exact full-model parametrizations of original microbundle chart restrictions. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.TopologicalMicrobundleChart
variable {B X F : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F] [Zero F]
  {s : C(B, X)} {π : C(X, B)} (c : TopologicalMicrobundleChart F s π)

/-- The parametrization from the actual restricted base product is jointly open. -/
theorem isOpenEmbedding_inverseOnBase (U : Opens B) (hU : U ≤ c.baseSet) :
    IsOpenEmbedding (c.inverseOnBase U hU) := by
  let k (y : U) : c.baseSet := ⟨y.val, hU y.property⟩
  have hk : IsOpenEmbedding k := IsOpenEmbedding.of_comp k c.baseSet.isOpenEmbedding'
    U.isOpenEmbedding'
  exact c.totalSet.isOpenEmbedding'.comp
    (c.homeomorph.symm.isOpenEmbedding.comp (hk.prodMap (IsOpenEmbedding.id (X := F))))

/-- Its range is the actual chart source restricted by the original base projection. -/
theorem range_inverseOnBase (U : Opens B) (hU : U ≤ c.baseSet) :
    range (c.inverseOnBase U hU) = c.chart.source ∩ π ⁻¹' (U : Set B) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨c.inverseOnBase_mem_source U hU z, ?_⟩
    change π (c.inverseOnBase U hU z) ∈ U
    rw [c.projection_inverseOnBase]
    exact z.1.property
  · rintro ⟨hx, hb⟩
    let y : U := ⟨π x, hb⟩
    exact ⟨(y, (c.chart x).2), c.inverseOnBase_coordinates U hU y x hx rfl⟩

/-- Each point in the original chart source lies over its open base. -/
theorem projection_mem_base_of_source {x : X} (hx : x ∈ c.chart.source) : π x ∈ c.baseSet := by
  have ht := c.chart.map_source hx
  rw [c.target_eq] at ht
  exact (c.chart_fst x hx) ▸ ht.1

/-- An admissible neighborhood fills a chart if its entire restriction over that chart
base is precisely the chart's original open source. -/
def FillsOverBase (N : Opens X) : Prop := c.chart.source = (N : Set X) ∩ π ⁻¹' (c.baseSet : Set B)

/-- The full source is parametrized, over its own base, on all model vectors. -/
theorem range_inverseOnBase_of_base_eq (U : Opens B) (hU : U = c.baseSet) :
    range (c.inverseOnBase U hU.le) = c.chart.source := by
  rw [c.range_inverseOnBase, inter_eq_left]
  intro x hx
  exact hU.symm ▸ c.projection_mem_base_of_source hx

end Smoothability.TopologicalMicrobundleChart
