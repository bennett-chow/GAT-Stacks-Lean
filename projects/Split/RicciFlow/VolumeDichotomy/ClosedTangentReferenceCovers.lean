/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceCoversDilation

/-! # One reference spatial cover supplies all actual negative tangent slices

The native metric-soliton model supplies the genuine slice dilations.
The reference covers are a spatial geometric premise, not a consequence
asserted here of a spacetime dimension estimate.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Native soliton homotheties transport the actual intrinsic singular
cover data from one specified actual reference slice to every actual slice. -/
theorem metricSoliton_metricSingularSpatialCovers_all_slices
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    (hsol : IsMetricSoliton F μ) (n : ℕ) (s : I)
    (href : MetricSingularSpatialCovers n (F.Slice s)) :
    ∀ t : I, MetricSingularSpatialCovers n (F.Slice t) := by
  obtain ⟨hI,X,hX,hXm,hXb,⟨S⟩⟩ := hsol
  let : MetricSpace X := hX
  let : MeasurableSpace X := hXm
  let : BorelSpace X := hXb
  intro t
  let : NeZero (solitonScale s) := ⟨(solitonScale_pos (hI.neg s.2)).ne'⟩
  let : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
  let e : F.Slice s ≃ᵈ F.Slice t :=
    (S.slice s).toDilationEquiv |>.trans
      (ScaledMetric.dilationEquiv (solitonScale s) X).symm |>.trans
      (ScaledMetric.dilationEquiv (solitonScale t) X) |>.trans
      (S.slice t).symm.toDilationEquiv
  exact href.map_dilation e

/-- Exact existing tangent-geometry field from covers on one specified
negative reference slice of the same tangent and its native soliton model. -/
theorem tangentSpatialMinkowskiCoverStatement_of_reference
    {I : Set ℝ} (T : MetricFlowPair.{u} I) (n : ℕ)
    (hsol : IsMetricSoliton (tangentNegativeFlow T) (tangentNegativeConjugate T))
    (s : T.times) (hs : (s : ℝ) < 0)
    (href : MetricSingularSpatialCovers n (T.flow.Slice s)) :
    TangentSpatialMinkowskiCoverStatement n T := by
  have hall := metricSoliton_metricSingularSpatialCovers_all_slices hsol n
    (⟨s,s.2,hs⟩ : ↥(T.times ∩ Iio (0 : ℝ))) href
  intro t ht
  exact hall ⟨t,t.2,ht⟩

end RicciFlow.VolumeDichotomy
