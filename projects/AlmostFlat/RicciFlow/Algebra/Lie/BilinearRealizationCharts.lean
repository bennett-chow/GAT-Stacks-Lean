/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.BilinearBracket
import RicciFlow.Algebra.Lie.WeakCompleteRealizationCharts
import RicciFlow.Analysis.InnerProductSpace.CoreCompatibility

/-! # A common smooth model for an actual bilinear weak coframe

The native-norm realization retains the common smooth model and its actual
realization charts, alongside the same complete smooth inverse fields. Every
norm, topology, bracket sign and identity differential is preserved exactly.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.ODE
open scoped Topology ContDiff Manifold
namespace ContinuousLinearMap
variable {L : Type*}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [T2Space M]

-- Bundling the dependent norm and inner-product instances makes exact transport
-- well-typed; this private predicate is only the public contract below.
private def realizationStatement
    (s : Σ n : NormedAddCommGroup L, @InnerProductSpace ℝ L _ n.toSeminormedAddCommGroup) :
    Prop :=
  letI : NormedAddCommGroup L := s.1
  letI : InnerProductSpace ℝ L := s.2
  ∀ [FiniteDimensional ℝ L], ∀
    (B : L →L[ℝ] L →L[ℝ] L)
    (_ : ∀ u v, B u v = -B v u)
    (_ : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (_ : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (_ : ∀ p,
      let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
      ∀ u v, ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I p).target →
        (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u ∂μ) =
          ∫ y, f y • B (a y u) (a y v) ∂μ),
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
            (fun y => (omegaNew y).symm v) x = (omegaNew x).symm (B u v)) ∧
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
            B (theta y a) (theta y b) = 0

private theorem core_realization [AddCommGroup L] [Module ℝ L]
    [c : InnerProductSpace.Core ℝ L] :
    realizationStatement (I := I) (M := M) (μ := μ)
      ⟨c.toNormedAddCommGroup,
        InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)⟩ := by
  let : NormedAddCommGroup L := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ L :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
  intro hfin B hskew hjac omega homega hweak
  let : LieRing L := B.lieRingOfSkewJacobi hskew hjac
  let : LieAlgebra ℝ L := B.lieAlgebraOfSkewJacobi hskew hjac
  exact LieAlgebra.exists_smooth_complete_realization_with_common_model omega homega hweak

variable [nL : NormedAddCommGroup L] [iL : InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]

/-- The native-norm complete realization retains a common smooth local model
and actual realization charts for the same coframe, with exactly bracket +B. -/
theorem exists_smooth_complete_realization_with_common_model
    (B : L →L[ℝ] L →L[ℝ] L)
    (hskew : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0)
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ∀ p, ContinuousOn
      (oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p)
      (extChartAt I p).target)
    (hweak : ∀ p,
      let a := oneFormInExtChart (fun x => (omega x).toContinuousLinearMap) p
      ∀ u v, ∀ f : P → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ (extChartAt I p).target →
        (∫ y, (fderiv ℝ f y u) • a y v - (fderiv ℝ f y v) • a y u ∂μ) =
          ∫ y, f y • B (a y u) (a y v) ∂μ) :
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
            (fun y => (omegaNew y).symm v) x = (omegaNew x).symm (B u v)) ∧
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
            B (theta y a) (theta y b) = 0 := by
  let c : InnerProductSpace.Core ℝ L := InnerProductSpace.toCore
  have hc : c.toNormedAddCommGroup = nL := InnerProductSpace.toCore_toNormedAddCommGroup
  have hp :
      (⟨c.toNormedAddCommGroup,
        InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)⟩ :
        Σ n : NormedAddCommGroup L, @InnerProductSpace ℝ L _ n.toSeminormedAddCommGroup) =
        ⟨nL, iL⟩ :=
    Sigma.ext hc InnerProductSpace.ofCore_toCore_heq
  have hreal := core_realization (L := L) (I := I) (M := M) (μ := μ)
  rw [hp] at hreal
  exact hreal B hskew hjac omega homega hweak

end ContinuousLinearMap
