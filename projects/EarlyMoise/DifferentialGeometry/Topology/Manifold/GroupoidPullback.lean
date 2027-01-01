import Mathlib.Geometry.Manifold.HasGroupoid

noncomputable section

open Set Function Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {H M C : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace C] {p : C → M} (hp : IsLocalHomeomorph p)

def coveringChart (x : C) : OpenPartialHomeomorph C H :=
  (hp.localInverseAt x).symm.trans (chartAt H (p x))


theorem coveringChart_apply (x y : C) : coveringChart (H := H) hp x y = chartAt H (p x) (p y) := by
  simp [coveringChart, OpenPartialHomeomorph.trans_apply]


theorem mem_coveringChart_source (x : C) : x ∈ (coveringChart (H := H) hp x).source := by
  simp [coveringChart]


theorem coveringChart_symm_projects (x : C) {y : H} (hy : y ∈ (coveringChart (H := H) hp x).target) :
    p ((coveringChart (H := H) hp x).symm y) = (chartAt H (p x)).symm y := by
  change p (hp.localInverseAt x ((chartAt H (p x)).symm y)) = _
  apply hp.apply_localInverseAt_of_mem
  exact hy.2


theorem coveringChart_transition_source (a b : C) :
    ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).source ⊆
      ((chartAt H (p a)).symm.trans (chartAt H (p b))).source := by
  intro y hy
  have ha : y ∈ (coveringChart (H := H) hp a).target := hy.1
  have hb : p ((coveringChart (H := H) hp a).symm y) ∈ (chartAt H (p b)).source := by
    have h := hy.2.2
    simpa only [OpenPartialHomeomorph.symm_symm, IsLocalHomeomorph.localInverseAt_symm, Set.mem_preimage] using h
  refine ⟨ha.1, ?_⟩
  change (chartAt H (p a)).symm y ∈ (chartAt H (p b)).source
  rw [← coveringChart_symm_projects (H := H) hp a ha]
  exact hb


theorem coveringChart_transition_eqOn (a b : C) :
    EqOn ((chartAt H (p a)).symm.trans (chartAt H (p b)))
      ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b))
      ((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).source := by
  intro y hy
  change chartAt H (p b) ((chartAt H (p a)).symm y) =
    coveringChart (H := H) hp b ((coveringChart (H := H) hp a).symm y)
  rw [coveringChart_apply, coveringChart_symm_projects (H := H) hp a hy.1]


@[instance_reducible]
def coveringChartedSpace : ChartedSpace H C where
  atlas := range (coveringChart (H := H) hp)
  chartAt := coveringChart (H := H) hp
  mem_chart_source := mem_coveringChart_source (H := H) hp
  chart_mem_atlas x := mem_range_self x

theorem covering_hasGroupoid (G : StructureGroupoid H)
    [HasGroupoid M G] [ClosedUnderRestriction G] :
    @HasGroupoid H _ C _ (coveringChartedSpace (H := H) hp) G := by
  let := coveringChartedSpace (H := H) hp
  refine ⟨?_⟩
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  have hbase := G.compatible (chart_mem_atlas H (p a)) (chart_mem_atlas H (p b))
  have h := StructureGroupoid.restr_mem_of_eqOn hbase
    (((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).open_source)
    (coveringChart_transition_eqOn (H := H) hp a b)
    (inter_self _ ▸ coveringChart_transition_source (H := H) hp a b)
  rwa [OpenPartialHomeomorph.restr_eq_of_source_subset
    (((coveringChart (H := H) hp a).symm.trans (coveringChart (H := H) hp b)).open_source.interior_eq ▸
      (Subset.refl _))] at h

end DifferentialGeometry.Topology.Manifold
