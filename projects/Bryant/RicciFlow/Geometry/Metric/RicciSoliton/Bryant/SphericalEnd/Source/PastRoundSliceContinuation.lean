/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import RicciFlow.MeasureTheory.Measure.PastIntervalContinuation

/-! # Forward iteration of spatial roundness from an ancient ray to all negative times -/
noncomputable section
open Set Filter MeasureTheory Bamler
namespace BryantBlueprint.SphericalEnd
universe u
variable {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- All strictly past slices are exactly round if a buffered forward round continuation
is available from each preceding finite interval of almost-everywhere round slices. -/
theorem round_slices_of_buffered_ancient_extension (hdom : Iio (0 : ℝ) ⊆ Q.times)
    {b : ℝ} (hb : b < 0)
    (hbase : ∀ᵐ t : ℝ, ∀ ht : t < b, ∃ e : Q.flow.Slice ⟨t,hdom (ht.trans hb)⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist ⟨t,ht.trans hb⟩ (e x) (e y))
    (hext : ∀ c : ℝ, ∀ hc : c < 0,
      (∀ᵐ t : ℝ, ∀ ht : t ∈ Ioo (c - 1) c,
        ∃ e : Q.flow.Slice ⟨t,hdom (ht.2.trans hc)⟩ ≃ RoundCylinder,
          ∀ x y, edist x y = cylinderSliceEDist ⟨t,ht.2.trans hc⟩ (e x) (e y)) →
      ∃ δ : ℝ, 0 < δ ∧ ∃ hδ : c + δ < 0, ∀ t : ℝ, ∀ ht : t ∈ Icc c (c + δ),
        ∃ e : Q.flow.Slice ⟨t,hdom (ht.2.trans_lt hδ)⟩ ≃ RoundCylinder,
          ∀ x y, edist x y = cylinderSliceEDist ⟨t,ht.2.trans_lt hδ⟩ (e x) (e y)) :
    HasRoundThreeCylinderSlices Q := by
  let A (t : ℝ) := ∀ ht : t < 0, ∃ e : Q.flow.Slice ⟨t,hdom ht⟩ ≃ RoundCylinder,
    ∀ x y, edist x y = cylinderSliceEDist ⟨t,ht⟩ (e x) (e y)
  have h₀ : ∀ᵐ t : ℝ, t < b → A t := hbase.mono fun _ h ht _ => h ht
  have h : ∀ t < 0, A t := Measure.forall_on_past_ray_of_buffered_extension hb h₀ (fun c hc H => by
    obtain ⟨δ,hδ,hcδ,H'⟩ := hext c hc (H.mono fun _ hh ht => hh ht (ht.2.trans hc))
    refine ⟨δ,hδ,fun t ht _ => H' t ht⟩)
  intro t
  exact ⟨hdom t.2,h t t.2 t.2⟩
end BryantBlueprint.SphericalEnd
