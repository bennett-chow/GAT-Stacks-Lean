/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.WeakRealizationManifold
import RicciFlow.Geometry.Manifold.CoframeRechart
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # A common local model for the same complete smooth realization

The existing weak-coframe construction also produces smooth realization charts
and the common exponential-integral form. This theorem retains them alongside
the very same smooth coframe and complete inverse fields. The common model has
its actual Maurer–Cartan equation and the original bracket sign.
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
/-- The complete smooth realization retains its actual common smooth model,
its invertible realization charts, and the original identity differential law. -/
theorem exists_smooth_complete_realization_with_common_model
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (hweak : ∀ p, HasWeakMaurerCartanEquationOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
        (extChartAt I p).target μ) :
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
        (∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = (omega x).toContinuousLinearMap) ∧
        ∃ g : M → PartialDiffeomorph 𝓘(ℝ, L) 𝓘(ℝ, L) M L ∞,
        ∃ theta : L → L →L[ℝ] L,
          (∀ x : M, x ∈ (g x).source) ∧ ContDiff ℝ ∞ theta ∧ theta 0 = 1 ∧
          (∀ i, ∀ y ∈ (g i).target, (theta y).IsInvertible) ∧
          (∀ i, ∀ y ∈ (g i).source,
            (theta (g i y)).comp (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, L) (g i) y) =
              (omegaNew y).toContinuousLinearMap) ∧
          ∀ y a b, fderiv ℝ theta y a b - fderiv ℝ theta y b a +
            ⁅theta y a, theta y b⁆ = 0 := by
  choose f hp hz hinverse hdf using fun p =>
    exists_partialDiffeomorph_realization_of_weak_in_chart
      (fun x => (omega x).toContinuousLinearMap) p
      (homega p) (hweak p) (omega p).bijective
  let cover (x : M) : ∃ p, x ∈ (f p).source := ⟨x, hp x⟩
  refine ⟨f, hp, ?_⟩
  let _ := chartedSpaceOfOpenCover (fun p => (f p).toOpenPartialHomeomorph) cover
  let hsm : IsManifold 𝓘(ℝ, L) ∞ M :=
    LocalCoframe.isManifold_coframe_charts f cover realizationForm contDiff_realizationForm
      hinverse (fun x => (omega x).toContinuousLinearMap) hdf
  refine ⟨hsm, ?_⟩
  let _ := hsm
  obtain ⟨omegaNew, g, hgeq, hnew, hsmooth, hrel⟩ :=
    LocalCoframe.exists_coframe_on_realization_atlas f cover realizationForm
      contDiff_realizationForm omega hinverse hdf
  have hsource (p : M) : (g p).source = (f p).source :=
    congrArg (fun e : OpenPartialHomeomorph M L => e.source) (hgeq p)
  have htarget (p : M) : (g p).target = (f p).target :=
    congrArg (fun e : OpenPartialHomeomorph M L => e.target) (hgeq p)
  refine ⟨omegaNew, hsmooth, ?_, ?_, hrel, g, realizationForm, ?_,
    contDiff_realizationForm, realizationForm_zero, ?_, hnew, realizationForm_maurerCartan⟩
  · intro u v x
    apply LocalCoframe.mlieBracket_inverse_coframe_of_chart (g x)
      realizationForm contDiff_realizationForm omegaNew
      (fun z hz => hinverse x z (by simpa only [← htarget x] using hz))
      (hnew x) continuousAdjoint (fun y _ => realizationForm_maurerCartan y) u v
    simpa only [hsource x] using hp x
  · intro v
    exact exists_globalIntegralCurve_of_compactSupport (fun y => (omegaNew y).symm v)
      (hsmooth v) (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  · intro x
    simpa only [hsource x] using hp x
  · intro i y hy
    exact hinverse i y (by simpa only [← htarget i] using hy)

end LieAlgebra
