/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelOnAmbientSlices
import RicciFlow.VolumeDichotomy.ClosedSurvivingNormalizedHeatLaw

/-! # Recovering an ambient heat law from matched regular chart families

The source and target here may be different physical slices. Only the lost mass
on the source side needs to tend to zero. This permits different families at each
stage of the exhaustion.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

/-- If a probability law agrees on matched restricted domains and the lost
source probability tends to zero, the entire pushforward probability laws agree. -/
theorem closedHeatLaw_eq_of_vanishing_source_loss (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → T) (g : Y → T)
    (hf : Measurable f) (hg : Measurable g) (A : ℕ → Set X) (B : ℕ → Set Y)
    (meas : ∀ j, MeasurableSet (A j)) (loss : Tendsto (fun j => μ (A j)ᶜ) atTop (𝓝 0))
    (localLaw : ∀ j, (μ.restrict (A j)).map f = (ν.restrict (B j)).map g) :
    μ.map f = ν.map g := by
  have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2
    inferInstance
  have : IsProbabilityMeasure (ν.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro S hS
  have bound (j : ℕ) : μ.map f S ≤ ν.map g S + μ (A j)ᶜ := by
    have split : μ.map f = (μ.restrict (A j)).map f + (μ.restrict (A j)ᶜ).map f := by
      rw [← Measure.map_add _ _ hf,Measure.restrict_add_restrict_compl (meas j)]
    rw [split,Measure.add_apply,localLaw]
    apply add_le_add (Measure.le_iff'.mp (Measure.map_mono Measure.restrict_le_self hg) S)
    rw [Measure.map_apply hf hS,Measure.restrict_apply (hf hS)]
    exact measure_mono inter_subset_right
  have lim : Tendsto (fun j => ν.map g S + μ (A j)ᶜ) atTop (𝓝 (ν.map g S)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ν.map g S)).add loss
  exact ge_of_tendsto' lim bound

/-- Laws on paired measurable pieces of disjoint regular chart families give the
law on their unions. Every index may have a different source and target piece. -/
theorem closedHeatLaw_disjoint_chart_union {ι : Type*} [Countable ι]
    (μ : Measure X) (ν : Measure Y) (f : X → T) (g : Y → T)
    (hf : Measurable f) (hg : Measurable g) (A : ι → Set X) (B : ι → Set Y)
    (ad : Pairwise (Disjoint on A)) (bd : Pairwise (Disjoint on B))
    (ma : ∀ i, MeasurableSet (A i)) (mb : ∀ i, MeasurableSet (B i))
    (each : ∀ i, (μ.restrict (A i)).map f = (ν.restrict (B i)).map g) :
    (μ.restrict (⋃ i, A i)).map f = (ν.restrict (⋃ i, B i)).map g := by
  ext S hS
  rw [Measure.map_apply hf hS,Measure.map_apply hg hS,Measure.restrict_iUnion_apply ad ma (hf hS),
    Measure.restrict_iUnion_apply bd mb (hg hS)]
  apply tsum_congr
  intro i
  simpa only [Measure.map_apply hf hS,Measure.map_apply hg hS] using
    congrArg (fun m : Measure T => m S) (each i)

/-- A law established using the literal chart embeddings is the restriction
of the corresponding ambient law to those two chart images. -/
theorem closedHeatLaw_on_ambient_images_of_embedded_law {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V] (μ : Measure X) (ν : Measure Y)
    (e : U → X) (j : V → Y) (me : MeasurableEmbedding e) (mj : MeasurableEmbedding j)
    (f : X → T) (g : Y → T) (hf : Measurable f) (hg : Measurable g)
    (chart : (μ.comap e).map (f ∘ e) = (ν.comap j).map (g ∘ j)) :
    (μ.restrict (range e)).map f = (ν.restrict (range j)).map g := by
  rw [← me.map_comap μ,← mj.map_comap ν,Measure.map_map hf me.measurable,
    Measure.map_map hg mj.measurable]
  exact chart

end RicciFlow.VolumeDichotomy
