import Mathlib.Geometry.Manifold.HasGroupoid

open Set Topology

namespace DifferentialGeometry.Topology.Manifold

variable {ι E M : Type*} [TopologicalSpace E] [TopologicalSpace M]

@[instance_reducible]
noncomputable def chartedSpaceOfOpenCover (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) : ChartedSpace E M where
  atlas := range e
  chartAt x := e (hcover x).choose
  mem_chart_source x := (hcover x).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem hasGroupoid_chartedSpaceOfOpenCover (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) (G : StructureGroupoid E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ G) :
    let _ := chartedSpaceOfOpenCover e hcover
    HasGroupoid M G := by
  let _ := chartedSpaceOfOpenCover e hcover
  refine ⟨?_⟩
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hcompat i j

variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace E P] [ChartedSpace E Q] [Nonempty E]
  {f : P → X} {g : Q → X}

@[instance_reducible]
noncomputable def chartedSpaceOfOpenEmbeddingUnion
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hcover : ∀ x : X, x ∈ range f ∨ x ∈ range g) : ChartedSpace E X :=
  chartedSpaceOfOpenCover
    (Sum.elim (fun c : atlas E P => c.1.lift_openEmbedding hf)
      (fun c : atlas E Q => c.1.lift_openEmbedding hg))
    (fun x => by
      rcases hcover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨Sum.inl ⟨chartAt E p, chart_mem_atlas E p⟩,
          mem_image_of_mem f (mem_chart_source E p)⟩
      · exact ⟨Sum.inr ⟨chartAt E q, chart_mem_atlas E q⟩,
          mem_image_of_mem g (mem_chart_source E q)⟩)

@[simp]
theorem atlas_chartedSpaceOfOpenEmbeddingUnion
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hcover : ∀ x : X, x ∈ range f ∨ x ∈ range g) :
    @atlas E _ X _ (chartedSpaceOfOpenEmbeddingUnion (E := E) hf hg hcover) =
      (fun c => c.lift_openEmbedding hf) '' atlas E P ∪
        (fun c => c.lift_openEmbedding hg) '' atlas E Q := by
  change range (Sum.elim (fun c : atlas E P => c.1.lift_openEmbedding hf)
    (fun c : atlas E Q => c.1.lift_openEmbedding hg)) = _
  rw [Sum.elim_range]
  congr 1 <;> ext c <;> simp only [mem_range, Subtype.exists, exists_prop, mem_image]

theorem hasGroupoid_chartedSpaceOfOpenEmbeddingUnion
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hcover : ∀ x : X, x ∈ range f ∨ x ∈ range g)
    (G : StructureGroupoid E) [HasGroupoid P G] [HasGroupoid Q G]
    (hcompat : ∀ c ∈ atlas E P, ∀ d ∈ atlas E Q,
      (c.lift_openEmbedding hf).symm.trans (d.lift_openEmbedding hg) ∈ G) :
    let _ := chartedSpaceOfOpenEmbeddingUnion (E := E) hf hg hcover
    HasGroupoid X G := by
  let _ := chartedSpaceOfOpenEmbeddingUnion (E := E) hf hg hcover
  refine ⟨?_⟩
  intro c d hc hd
  change c ∈ @atlas E _ X _ (chartedSpaceOfOpenEmbeddingUnion (E := E) hf hg hcover) at hc
  change d ∈ @atlas E _ X _ (chartedSpaceOfOpenEmbeddingUnion (E := E) hf hg hcover) at hd
  rw [atlas_chartedSpaceOfOpenEmbeddingUnion] at hc hd
  rcases hc with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;>
    rcases hd with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact G.compatible hc hd
  · exact hcompat c hc d hd
  · simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using G.symm (hcompat d hd c hc)
  · rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
    exact G.compatible hc hd

variable (U V : TopologicalSpace.Opens X) [ChartedSpace E U] [ChartedSpace E V]

@[instance_reducible]
noncomputable def chartedSpaceOfOpenUnion : ChartedSpace E ↥(U ⊔ V) :=
  chartedSpaceOfOpenEmbeddingUnion
    (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_left : U ≤ U ⊔ V))
    (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_right : V ≤ U ⊔ V))
    (fun x => by
      rcases x.2 with hx | hx
      · exact Or.inl ⟨⟨x.1, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x.1, hx⟩, rfl⟩)

theorem atlas_chartedSpaceOfOpenUnion :
    @atlas E _ ↥(U ⊔ V) _ (chartedSpaceOfOpenUnion (E := E) U V) =
      (fun c => c.lift_openEmbedding
        (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_left : U ≤ U ⊔ V))) '' atlas E U ∪
      (fun c => c.lift_openEmbedding
        (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_right : V ≤ U ⊔ V))) '' atlas E V := by
  unfold chartedSpaceOfOpenUnion
  exact atlas_chartedSpaceOfOpenEmbeddingUnion _ _ _

theorem hasGroupoid_chartedSpaceOfOpenUnion
    (G : StructureGroupoid E) [HasGroupoid U G] [HasGroupoid V G]
    (hcompat : ∀ c ∈ atlas E U, ∀ d ∈ atlas E V,
      (c.lift_openEmbedding
        (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_left : U ≤ U ⊔ V))).symm.trans
      (d.lift_openEmbedding
        (TopologicalSpace.Opens.isOpenEmbedding_of_le (le_sup_right : V ≤ U ⊔ V))) ∈ G) :
    let _ := chartedSpaceOfOpenUnion (E := E) U V
    HasGroupoid ↥(U ⊔ V) G := by
  unfold chartedSpaceOfOpenUnion
  exact hasGroupoid_chartedSpaceOfOpenEmbeddingUnion _ _ _ G hcompat

end DifferentialGeometry.Topology.Manifold
