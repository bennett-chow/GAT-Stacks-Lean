/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.WeakRealizationManifold
import RicciFlow.Geometry.Manifold.CoframeRechart
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Complete smooth realization of an actual compact weak Lie coframe

The new smooth atlas and coframe are constructed from the weak equation.
Compactness, which depends only on the unchanged topology, gives complete
flows for the actual inverse fields. This is not yet an integrating group.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.ODE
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
  [CompactSpace M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- A compact manifold with an actual continuous weak Lie coframe admits
a produced smooth realization atlas and complete smooth inverse fields
realizing the original Lie bracket. The coframe is exactly transported by
the identity's actual differential. No solvability, nilpotence, group, or
assumed complete action occurs. -/
theorem exists_smooth_complete_realization_of_weak_in_charts
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] L)
    (homega : ∀ p, ContinuousOn (oneFormInExtChart omega p) (extChartAt I p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt I p).target μ)
    (hcoframe : ∀ p, Function.Bijective (omega p)) :
    ∃ f : M → PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
    ∃ hp : ∀ p, p ∈ (f p).source,
      let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph)
        (fun p => ⟨p, hp p⟩)
      ∃ hsm : IsManifold 𝓘(ℝ, L) ∞ M,
      let _ := hsm
      ∃ omegaNew : ∀ x : M, TangentSpace 𝓘(ℝ, L) x ≃L[ℝ] L,
        (∀ v : L, ContMDiff 𝓘(ℝ, L) (𝓘(ℝ, L)).tangent ∞
          (fun x => (⟨x, (omegaNew x).symm v⟩ : TangentBundle 𝓘(ℝ, L) M))) ∧
        (∀ u v : L, ∀ x : M,
          VectorField.mlieBracket 𝓘(ℝ, L) (fun y => (omegaNew y).symm u)
            (fun y => (omegaNew y).symm v) x = (omegaNew x).symm ⁅u, v⁆) ∧
        (∀ v : L, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
          IsMIntegralCurve γ (fun y => (omegaNew y).symm v)) ∧
        ∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = omega x := by
  choose f hp hz hinverse hdf using fun p =>
    exists_partialDiffeomorph_realization_of_weak_in_chart omega p
      (homega p) (hweak p) (hcoframe p)
  let old (x : M) : TangentSpace I x ≃L[ℝ] L :=
    (LinearEquiv.ofBijective (omega x).toLinearMap (hcoframe x)).toContinuousLinearEquiv
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  refine ⟨f, hp, ?_⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  let hsm : IsManifold 𝓘(ℝ, L) ∞ M :=
    LocalCoframe.isManifold_coframe_charts f cover realizationForm contDiff_realizationForm
      hinverse omega hdf
  refine ⟨hsm, ?_⟩
  let _ := hsm
  obtain ⟨omegaNew, g, hgeq, hnew, hsmooth, hrel⟩ :=
    LocalCoframe.exists_coframe_on_realization_atlas f cover realizationForm
      contDiff_realizationForm old hinverse hdf
  have hsource (p : M) : (g p).source = (f p).source :=
    congrArg (fun e : OpenPartialHomeomorph M L => e.source) (hgeq p)
  have htarget (p : M) : (g p).target = (f p).target :=
    congrArg (fun e : OpenPartialHomeomorph M L => e.target) (hgeq p)
  refine ⟨omegaNew, hsmooth, ?_, ?_, hrel⟩
  · intro u v x
    apply LocalCoframe.mlieBracket_inverse_coframe_of_chart (g x)
      realizationForm contDiff_realizationForm omegaNew
      (fun z hz => hinverse x z (by simpa only [← htarget x] using hz))
      (hnew x) continuousAdjoint (fun y _ => realizationForm_maurerCartan y) u v
    simpa only [hsource x] using hp x
  · intro v
    exact exists_globalIntegralCurve_of_compactSupport (fun y => (omegaNew y).symm v)
      (hsmooth v) (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

end LieAlgebra
