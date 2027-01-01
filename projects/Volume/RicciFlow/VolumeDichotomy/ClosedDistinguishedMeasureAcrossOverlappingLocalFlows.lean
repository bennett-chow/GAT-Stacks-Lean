/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatLawOnOverlappingCharacteristicCharts

/-! # Gluing distinguished partial transports on the actual endpoint images -/
noncomputable section
open Set Function MeasureTheory
namespace RicciFlow.VolumeDichotomy
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]

/-- A measurable representative of the endpoint on the whole source slice can
be constructed from compatible chart maps. Its values off the surviving domain
do not enter either transport law. -/
theorem closedEndpoint_exists_measurable_of_chart_agreement (y₀ : Y)
    (e : (i : ℕ) → U i → X) (k : (i : ℕ) → U i → Y)
    (me : ∀ i, MeasurableEmbedding (e i)) (mk : ∀ i, Measurable (k i))
    (compatible : ∀ i j x y, e i x = e j y → k i x = k j y) :
    ∃ f : X → Y, Measurable f ∧ ∀ i x, f (e i x) = k i x := by
  choose g mg extensionEq using fun i => (me i).exists_measurable_extend (mk i) (fun _ => ⟨y₀⟩)
  have atPoint (i : ℕ) (x : U i) : g i (e i x) = k i x := congrFun (extensionEq i) x
  obtain ⟨f,mf,agrees⟩ := exists_measurable_piecewise (fun i => range (e i))
    (fun i => (me i).measurableSet_range) g mg (by
      intro i j _ z hz
      obtain ⟨x,ex⟩ := hz.1
      obtain ⟨y,ey⟩ := hz.2
      exact (ex ▸ atPoint i x).trans ((compatible i j x y (ex.trans ey.symm)).trans
        (ey ▸ (atPoint j y).symm)))
  exact ⟨f,mf,fun i x => (agrees i ⟨x,rfl⟩).trans (atPoint i x)⟩

/-- The map constructed on the surviving source sends its distinguished mass
exactly to the distinguished mass on the matching target union. No loss or
exhaustion assumption is needed. -/
theorem closedDistinguishedTransport_on_union_of_local_flows
    (μ : Measure X) (ν : Measure Y) (y₀ : Y)
    (e : (i : ℕ) → U i → X) (k : (i : ℕ) → U i → Y)
    (me : ∀ i, MeasurableEmbedding (e i)) (mk : ∀ i, MeasurableEmbedding (k i))
    (matching : ∀ i j x y, e i x = e j y ↔ k i x = k j y)
    (localMass : ∀ i, (μ.comap (e i)).map (k i) = ν.restrict (range (k i))) :
    ∃ f : X → Y, Measurable f ∧ (∀ i x, f (e i x) = k i x) ∧
      (μ.restrict (⋃ i, range (e i))).map f = ν.restrict (⋃ i, range (k i)) := by
  obtain ⟨f,mf,agrees⟩ := closedEndpoint_exists_measurable_of_chart_agreement y₀ e k me
    (fun i => (mk i).measurable) (fun i j x y => (matching i j x y).mp)
  have law (i : ℕ) (A : Set (U i)) :
      (μ.restrict (e i '' A)).map f = (ν.restrict (k i '' A)).map id := by
    have same : μ.comap (e i) = ν.comap (k i) := by
      rw [← (mk i).comap_map (μ.comap (e i)),localMass i,← (mk i).map_comap ν,
        (mk i).comap_map]
    simpa only [Measure.map_id,image_id] using closedHeatLaw_on_transported_chart_subsets
      μ ν (e i) (k i) id (me i) (mk i) MeasurableEmbedding.id f id mf measurable_id
      (by simpa only [Measure.map_id] using same) (agrees i) A
  have unionLaw := closedHeatLaw_on_overlapping_chart_images μ ν f id mf measurable_id e k
    (fun i => (me i).measurableSet_range) (fun i => (mk i).measurableSet_range) matching law
  exact ⟨f,mf,agrees,by simpa only [Measure.map_id] using unionLaw⟩

end RicciFlow.VolumeDichotomy
