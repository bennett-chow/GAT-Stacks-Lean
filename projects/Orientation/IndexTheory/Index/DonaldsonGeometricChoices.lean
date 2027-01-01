import IndexTheory.Index.GeometricChoices4
import IndexTheory.Donaldson.Assembly

/-!
# Geometric choices for the unchanged Donaldson target

This downstream module uses the actual integral singular fundamental-class
predicate in `Targets`. The common index layer does not import this module.
The model's standard real orientation is fixed here; its integral local generator
remains an explicit calibration. No analytic integration normalization, spin-c
existence, or Seiberg--Witten bound is asserted.
-/

noncomputable section
open IndexTheory.Donaldson
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace IndexTheory.Index

/-- The standard ordered orthonormal basis orientation on the four-dimensional
model, reindexed only to match the intrinsic smooth-orientation carrier. -/
def euclideanModelOrientation4 :
    Orientation ℝ Model4 (Fin (Module.finrank ℝ Model4)) :=
  Orientation.reindex ℝ Model4 (finCongr finrank_euclideanSpace_fin).symm
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

/-- For any fixed model generator, the original manifold hypotheses produce a
metric and a smooth orientation agreeing with the supplied actual class `u`. -/
theorem exists_geometricChoices_for_fundamentalClass4
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]
    (c : integralLocalHomology 4 (0 : Model4))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    ∃ (_g : SmoothRiemannianMetric 𝓘(ℝ, Model4) M)
      (o : SmoothOrientation 𝓘(ℝ, Model4) M),
      IsCalibratedFundamentalClass euclideanModelOrientation4 c o u :=
  exists_smoothMetric_calibratedFundamentalClass finrank_euclideanSpace_fin
    euclideanModelOrientation4 c hc u hu

/-- A local integral calibration exists, so geometric-choice existence does not
add a hypothesis to the original Donaldson target. The remaining analytic sign
comparison must use this same calibration. -/
theorem exists_calibratedGeometricChoices_for_fundamentalClass4
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    ∃ (c : integralLocalHomology 4 (0 : Model4))
      (_g : SmoothRiemannianMetric 𝓘(ℝ, Model4) M)
      (o : SmoothOrientation 𝓘(ℝ, Model4) M),
      Function.Bijective (fun k : ℤ => k • c) ∧
      IsCalibratedFundamentalClass euclideanModelOrientation4 c o u := by
  have hex := exists_integralLocalHomology_generator (0 : Model4)
  rw [finrank_euclideanSpace_fin] at hex
  obtain ⟨c, hc⟩ := hex
  obtain ⟨g, o, ho⟩ := exists_geometricChoices_for_fundamentalClass4 M c hc u hu
  exact ⟨c, g, o, hc, ho⟩

/-- A proof of the SW bound with these auxiliary geometric choices for one fixed
calibration suffices for the unchanged `SWBoundGoal`. This is a conditional
reduction, not an SW bound. -/
theorem swBoundGoal_of_calibratedGeometricChoices
    (c : integralLocalHomology 4 (0 : Model4))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M],
      ∀ (_g : SmoothRiemannianMetric 𝓘(ℝ, Model4) M)
        (o : SmoothOrientation 𝓘(ℝ, Model4) M),
        ∀ u : integralSingularHomology 4 M, IsFundamentalClass4 u →
          IsCalibratedFundamentalClass euclideanModelOrientation4 c o u →
          PositiveDefinite (-intersectionForm u) → SWIndexBound (intersectionForm u)) :
    SWBoundGoal := by
  intro M _ _ _ _ _ _ u hu hneg
  obtain ⟨g, o, ho⟩ := exists_geometricChoices_for_fundamentalClass4 M c hc u hu
  exact h M g o u hu ho hneg

end IndexTheory.Index
