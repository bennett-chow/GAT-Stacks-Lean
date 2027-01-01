/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatLawFromSurvivingChartFamilies

/-! # Restricting a physical heat comparison to arbitrary pieces of its chart -/
noncomputable section
open Set Function MeasureTheory
namespace RicciFlow.VolumeDichotomy
variable {U V X Y T : Type*} [MeasurableSpace U] [MeasurableSpace V]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

private theorem map_restricted_comap_on_image (m : Measure X) (ι : U → X)
    (hι : MeasurableEmbedding ι) (S : Set U) :
    ((m.comap ι).restrict S).map ι = m.restrict (ι '' S) := by
  rw [hι.restrict_comap,hι.map_comap,Measure.restrict_restrict hι.measurableSet_range,
    inter_eq_self_of_subset_right (image_subset_range ι S)]

/-- A partial transport and equality of the two observables along its map give
the ambient law on each paired subdomain. The set may carry positive boundary mass. -/
theorem closedHeatLaw_on_transported_chart_subsets
    (μ : Measure X) (ν : Measure Y) (e : U → X) (j : V → Y) (D : U → V)
    (me : MeasurableEmbedding e) (mj : MeasurableEmbedding j) (mD : MeasurableEmbedding D)
    (f : X → T) (g : Y → T) (hf : Measurable f) (hg : Measurable g)
    (mass : (μ.comap e).map D = ν.comap j) (weight : ∀ x, f (e x) = g (j (D x))) (C : Set U) :
    (μ.restrict (e '' C)).map f = (ν.restrict (j '' (D '' C))).map g := by
  have part : ((μ.comap e).restrict C).map D = (ν.comap j).restrict (D '' C) := by
    rw [← mass,mD.restrict_map,preimage_image_eq _ mD.injective]
  rw [← map_restricted_comap_on_image μ e me C,← map_restricted_comap_on_image ν j mj (D '' C),
    Measure.map_map hf me.measurable,
    Measure.map_map hg mj.measurable,← part,Measure.map_map (hg.comp mj.measurable) mD.measurable]
  exact congrArg (fun h : U → T => ((μ.comap e).restrict C).map h) (funext weight)

end RicciFlow.VolumeDichotomy
