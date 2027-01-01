/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling

/-!
# Graph couplings of deterministic maps
-/

namespace MeasureTheory.Measure

/-- The graph pushforward couples a measure to its image under a measurable map. -/
theorem isCoupling_graph
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    (μ.map (fun x => (x, f x))).IsCoupling μ (μ.map f) := by
  constructor
  · exact (Measure.fst_map_prodMk measurable_id hf).trans Measure.map_id
  · exact Measure.snd_map_prodMk measurable_id hf


end MeasureTheory.Measure
