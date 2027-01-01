/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPrescribedSliceCompactCores
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Laws of moving observables on full-mass comparison charts -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem mapsTo_open_eventually_of_chart_convergence
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] {v : ℕ → X → Y} {w : X → Y}
    (lim : TendstoLocallyUniformly v w atTop) (cw : Continuous w)
    {C : Set X} (compact : IsCompact C) {U : Set Y} (hU : IsOpen U) (sub : MapsTo w C U) :
    ∀ᶠ i in atTop, MapsTo (v i) C U := by
  obtain ⟨δ,pos,thick⟩ := (compact.image cw).exists_thickening_subset_open hU sub.image_subset
  have unif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
    (lim.tendstoLocallyUniformlyOn (s := C))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif δ pos] with i hi x hx
  exact thick (Metric.mem_thickening_iff.mpr ⟨w x,mem_image_of_mem _ hx,by
    simpa only [dist_comm] using hi x hx⟩)

/-- Compact mass tests on the given row maps determine the weak law of any
observable that converges locally uniformly in the full-mass atlas. The
compact tests are taken before choosing the observable or the target open set. -/
theorem closedLaw_tendsto_on_full_mass_charts
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {Z : Type*} [MeasurableSpace Z]
    {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure Z)
    {ι : Type*} {Y : ι → Type*} [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, Y j → X) (he : ∀ j, IsOpenEmbedding (e j))
    (row : ∀ j, ℕ → Y j → Z)
    (full : (μ : Measure X) (⋃ j, range (e j)) = 1)
    (mass : ∀ (n : ℕ) (j : Fin n → ι) (C : ∀ l, Set (Y (j l))), (∀ l, IsCompact (C l)) →
      Pairwise (fun l m => Disjoint (e (j l) '' C l) (e (j m) '' C m)) →
      Tendsto (fun i => (ν i : Measure Z) (⋃ l, row (j l) i '' C l)) atTop
        (𝓝 ((μ : Measure X) (⋃ l, e (j l) '' C l))))
    (F : X → S) (f : ℕ → Z → S) (hF : AEMeasurable F (μ : Measure X))
    (hf : ∀ᶠ i in atTop, AEMeasurable (f i) (ν i : Measure Z))
    (cont : ∀ j, Continuous (F ∘ e j))
    (conv : ∀ j, TendstoLocallyUniformly (fun i => f i ∘ row j i) (F ∘ e j) atTop) :
    Tendsto (fun i => (ν i).map (f i)) atTop (𝓝 (μ.map F)) := by
  classical
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  rw [μ.map_apply' hF hU.measurableSet,le_liminf_iff]
  intro a ha
  let W j := (F ∘ e j) ⁻¹' U
  have hopen j : IsOpen (W j) := hU.preimage (cont j)
  let E (j : ι) (x : W j) := e j x.val
  have openEmb j : IsOpenEmbedding (E j) := (he j).comp (hopen j).isOpenEmbedding_subtypeVal
  have un : (⋃ j, range (E j)) = F ⁻¹' U ∩ ⋃ j, range (e j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,z,rfl⟩ := mem_iUnion.mp hx
      exact ⟨z.property,mem_iUnion.mpr ⟨j,z.val,rfl⟩⟩
    · rintro ⟨hit,hx⟩
      obtain ⟨j,z,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,⟨z,hit⟩,rfl⟩
  have conull := (mem_ae_iff_prob_eq_one (μ := (μ : Measure X))
    (isOpen_iUnion fun j => (he j).isOpen_range).measurableSet).mpr full
  have high : a < (μ : Measure X) (⋃ j, range (E j)) := by
    rw [un, measure_inter_conull (mem_ae_iff.mp conull)]
    exact ha
  obtain ⟨n,j,K,hK,sep,hit⟩ := exists_prescribed_disjoint_compact_slice_pieces
    (μ : Measure X) E openEmb high
  let C (l : Fin n) := Subtype.val '' K l
  have im (l : Fin n) : e (j l) '' C l = E (j l) '' K l := image_image _ _ _
  have compact l : IsCompact (C l) := (hK l).image continuous_subtype_val
  have dis : Pairwise fun l m => Disjoint (e (j l) '' C l) (e (j m) '' C m) := by
    simpa only [im] using sep
  have level : a < (μ : Measure X) (⋃ l, e (j l) '' C l) := by simpa only [im] using hit
  have placed (l : Fin n) : ∀ᶠ i in atTop, MapsTo (f i ∘ row (j l) i) (C l) U := by
    apply mapsTo_open_eventually_of_chart_convergence (conv _) (cont _) (compact _) hU
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  filter_upwards [(mass n j C compact dis).eventually (lt_mem_nhds level),
    eventually_all.mpr placed,hf] with i low yes measurable
  rw [(ν i).map_apply' measurable hU.measurableSet]
  exact low.trans_le (measure_mono (iUnion_subset fun l => by
    rintro _ ⟨x,hx,rfl⟩
    exact yes l hx))

end RicciFlow.VolumeDichotomy
