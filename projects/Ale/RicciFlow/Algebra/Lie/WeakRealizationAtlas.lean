/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.WeakRealizationManifold
import RicciFlow.Geometry.Manifold.CoframeAtlas
import RicciFlow.Geometry.Manifold.AtlasIdentity

/-! # A produced smooth realization atlas for an arbitrary weak Lie coframe

All charts are constructed from the actual chartwise weak equation. The
topological space and original coefficient core are unchanged, and the
identity with the original manifold is proved C1 in both directions.
-/

noncomputable section
open MeasureTheory Set Manifold DifferentialGeometry.Topology.Manifold
open scoped Topology ContDiff Manifold
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A continuous chartwise weak Maurer--Cartan coframe for any real finite
dimensional Lie algebra produces normalized realization charts and their
actual smooth covering atlas, with a C1 identity diffeomorphism to the
original atlas. No group or nilpotence assumption occurs. -/
theorem exists_smooth_realization_atlas_of_weak_in_charts
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt I p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt I p).target μ)
    (hcoframe : ∀ p, Function.Bijective (omega p)) :
    ∃ f : M → PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
    ∃ hp : ∀ p, p ∈ (f p).source,
      (∀ p, f p p = 0) ∧
      (∀ p, ∀ z ∈ (f p).target, (realizationForm z).IsInvertible) ∧
      (∀ p, ∀ x ∈ (f p).source,
        (realizationForm (f p x)).comp (mfderiv I 𝓘(ℝ, L) (f p) x) = omega x) ∧
      let _ := DifferentialGeometry.Topology.Manifold.chartedSpaceOfOpenCover
        (fun p => (f p).toOpenPartialHomeomorph) (fun x => ⟨x, hp x⟩)
      IsManifold 𝓘(ℝ, L) ∞ M ∧ ∃ e : Diffeomorph I 𝓘(ℝ, L) M M 1,
        (e : M → M) = id ∧ (e.symm : M → M) = id := by
  choose f hp hz hinv hdf using fun p =>
    exists_partialDiffeomorph_realization_of_weak_in_chart omega p
      (homega p) (hweak p) (hcoframe p)
  refine ⟨f, hp, hz, hinv, hdf, ?_⟩
  let _ := DifferentialGeometry.Topology.Manifold.chartedSpaceOfOpenCover
    (fun p => (f p).toOpenPartialHomeomorph) (fun x => ⟨x, hp x⟩)
  constructor
  · exact LocalCoframe.isManifold_coframe_charts f (fun x => ⟨x, hp x⟩)
      realizationForm contDiff_realizationForm hinv omega hdf
  · exact exists_identity_diffeomorph_of_partialDiffeomorph_cover
      f (fun x => ⟨x, hp x⟩)

end LieAlgebra
