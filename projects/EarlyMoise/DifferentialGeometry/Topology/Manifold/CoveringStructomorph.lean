import DifferentialGeometry.Topology.Manifold.GroupoidPullback

open Set

namespace DifferentialGeometry.Topology.Manifold

variable {H M C D : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [TopologicalSpace C] [TopologicalSpace D] [ChartedSpace H M]
  {p : C → M} {q : D → M} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
  (G : StructureGroupoid H) [HasGroupoid M G] [ClosedUnderRestriction G]

noncomputable def coveringStructomorph (e : C ≃ₜ D) (he : ∀ x, q (e x) = p x) :
    letI := coveringChartedSpace (H := H) hp
    letI := coveringChartedSpace (H := H) hq
    Structomorph G C D := by
  letI := coveringChartedSpace (H := H) hp
  letI := coveringChartedSpace (H := H) hq
  refine { toHomeomorph := e, mem_groupoid := ?_ }
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  let t := (coveringChart (H := H) hp a).symm.trans
    (e.toOpenPartialHomeomorph.trans (coveringChart (H := H) hq b))
  change t ∈ G
  have hs : t.source ⊆ ((chartAt H (p a)).symm.trans (chartAt H (q b))).source := by
    intro y hy
    have hb : q (e ((coveringChart (H := H) hp a).symm y)) ∈
        (chartAt H (q b)).source := by
      simpa only [OpenPartialHomeomorph.symm_symm,
        IsLocalHomeomorph.localInverseAt_symm, Set.mem_preimage,
        Homeomorph.toOpenPartialHomeomorph_apply] using hy.2.2.2
    refine ⟨hy.1.1, ?_⟩
    rw [he, coveringChart_symm_projects (H := H) hp a hy.1] at hb
    exact hb
  have heq : EqOn ((chartAt H (p a)).symm.trans (chartAt H (q b))) t t.source := by
    intro y hy
    change chartAt H (q b) ((chartAt H (p a)).symm y) =
      coveringChart (H := H) hq b (e ((coveringChart (H := H) hp a).symm y))
    rw [coveringChart_apply, he, coveringChart_symm_projects (H := H) hp a hy.1]
  have h := StructureGroupoid.restr_mem_of_eqOn
    (G.compatible (chart_mem_atlas H (p a)) (chart_mem_atlas H (q b)))
    t.open_source heq (inter_self _ ▸ hs)
  rwa [OpenPartialHomeomorph.restr_eq_of_source_subset
    (t.open_source.interior_eq ▸ (Subset.refl _))] at h

@[simp]
theorem coveringStructomorph_toHomeomorph (e : C ≃ₜ D) (he : ∀ x, q (e x) = p x) :
    letI := coveringChartedSpace (H := H) hp
    letI := coveringChartedSpace (H := H) hq
    (coveringStructomorph hp hq G e he).toHomeomorph = e := rfl

end DifferentialGeometry.Topology.Manifold
