/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDistinguishedMeasureAcrossOverlappingLocalFlows

/-! # Exact distinguished transport through a change of chart at an intermediate slice -/
noncomputable section
open Set Function MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Composing two genuine partial transports retains exactly the points that
survive both stages. The inverse endpoint in the second interval identifies the
literal subset of the last slice carrying their mass. -/
theorem closedCharacteristic_transport_through_intermediate_slice
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ω : Measure Z) (f : X → Y) (g : Y → Z) (j : Z → Y)
    (mf : Measurable f) (mg : Measurable g) (mj : Measurable j)
    (S : Set X) (T U : Set Y) (V : Set Z) (mt : MeasurableSet T) (mu : MeasurableSet U)
    (leftInverse : ∀ y ∈ U, j (g y) = y)
    (first : (μ.restrict S).map f = ν.restrict T) (second : (ν.restrict U).map g = ω.restrict V) :
    (μ.restrict ((f ⁻¹' U) ∩ S)).map (g ∘ f) = ω.restrict ((j ⁻¹' T) ∩ V) := by
  have mid : (μ.restrict ((f ⁻¹' U) ∩ S)).map f = ν.restrict (U ∩ T) := by
    rw [← Measure.restrict_restrict (mf mu),← Measure.restrict_map mf mu,first,
      Measure.restrict_restrict mu]
  have pre : g ⁻¹' (j ⁻¹' T) ∩ U = U ∩ T := by
    ext y
    constructor
    · intro h
      exact ⟨h.2,leftInverse y h.2 ▸ h.1⟩
    · intro h
      exact ⟨show j (g y) ∈ T by simpa only [leftInverse y h.1] using h.2,h.1⟩
  rw [← Measure.map_map mg mf,mid,← Measure.restrict_restrict (mj mt),← second,
    Measure.restrict_map mg (mj mt),Measure.restrict_restrict (mg (mj mt)),pre]

/-- The forward and reverse endpoints obtained from the same chart family are
inverse on the surviving domains. The two exact mass laws use the same measures. -/
theorem closedCharacteristic_forward_backward_transports
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (μ : Measure X) (ν : Measure Y)
    (x₀ : X) (y₀ : Y) (e : (i : ℕ) → U i → X) (k : (i : ℕ) → U i → Y)
    (me : ∀ i, MeasurableEmbedding (e i)) (mk : ∀ i, MeasurableEmbedding (k i))
    (matching : ∀ i j x y, e i x = e j y ↔ k i x = k j y)
    (localMass : ∀ i, (μ.comap (e i)).map (k i) = ν.restrict (range (k i))) :
    let S := ⋃ i, range (e i)
    let T := ⋃ i, range (k i)
    ∃ (f : X → Y) (g : Y → X), Measurable f ∧ Measurable g ∧
      (∀ i x, f (e i x) = k i x ∧ g (k i x) = e i x) ∧
      (∀ x ∈ S, g (f x) = x) ∧ (∀ y ∈ T, f (g y) = y) ∧
      (μ.restrict S).map f = ν.restrict T ∧ (ν.restrict T).map g = μ.restrict S := by
  intro S T
  have rev (i : ℕ) : (ν.comap (k i)).map (e i) = μ.restrict (range (e i)) := by
    have eq := congrArg (fun η : Measure Y => η.comap (k i)) (localMass i)
    rw [(mk i).comap_map,← (mk i).map_comap ν,(mk i).comap_map] at eq
    rw [← eq,(me i).map_comap]
  obtain ⟨f,mf,fwd,law⟩ := closedDistinguishedTransport_on_union_of_local_flows μ ν y₀
    e k me mk matching localMass
  obtain ⟨g,mg,bwd,back⟩ := closedDistinguishedTransport_on_union_of_local_flows ν μ x₀
    k e mk me (fun i j x y => (matching i j x y).symm) rev
  refine ⟨f,g,mf,mg,fun i x => ⟨fwd i x,bwd i x⟩,?_,?_,law,back⟩
  · intro x hx
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hx
    rw [fwd,bwd]
  · intro y hy
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp hy
    rw [bwd,fwd]

end RicciFlow.VolumeDichotomy
