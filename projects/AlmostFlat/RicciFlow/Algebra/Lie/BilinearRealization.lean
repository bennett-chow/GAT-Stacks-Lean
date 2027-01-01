/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.BilinearBracket
import RicciFlow.Algebra.Lie.WeakCompleteRealization
import RicciFlow.Analysis.InnerProductSpace.CoreRecovery

/-! # Smooth complete realization of an actual bilinear weak coframe

The actual bracket B constructs the Lie algebra used by the realization engine.
Its original inner product, norm and topology are retained exactly. The produced
smooth coframe is related to the original weak coframe by the identity's actual
differential; its inverse fields are complete and have bracket +B.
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

private theorem innerProduct_heq {E : Type*} {n₁ n₂ : NormedAddCommGroup E}
    (i₁ : @InnerProductSpace ℝ E _ n₁.toSeminormedAddCommGroup)
    (i₂ : @InnerProductSpace ℝ E _ n₂.toSeminormedAddCommGroup)
    (hn : n₁ = n₂) (hm : HEq i₁.toModule i₂.toModule) (hi : i₁.toInner = i₂.toInner) :
    HEq i₁ i₂ := by
  cases hn
  have hm' := eq_of_heq hm
  have eq_module (a b : @NormedSpace ℝ E _ n₁.toSeminormedAddCommGroup)
      (hm : a.toModule = b.toModule) : a = b := by
    cases a
    cases b
    cases hm
    rfl
  have hns := eq_module i₁.toNormedSpace i₂.toNormedSpace hm'
  cases i₁
  cases i₂
  cases hns
  cases hi
  rfl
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
        ∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = (omega x).toContinuousLinearMap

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
  exact LieAlgebra.exists_smooth_complete_realization_of_weak_in_charts
    (fun x => (omega x).toContinuousLinearMap) homega hweak
    (fun x => (omega x).bijective)

variable [nL : NormedAddCommGroup L] [iL : InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]

/-- An actual nondegenerate continuous weak coframe with a skew Jacobi bilinear
bracket has a smooth realization with complete inverse fields, in the original
coefficient norm and topology and with exactly the same bracket sign. -/
theorem exists_smooth_complete_realization_of_weak_coframe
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
        ∀ x : M, (omegaNew x).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, L) (id : M → M) x) = (omega x).toContinuousLinearMap := by
  let c : InnerProductSpace.Core ℝ L := InnerProductSpace.toCore
  have hc : c.toNormedAddCommGroup = nL := InnerProductSpace.toCore_toNormedAddCommGroup
  have hp :
      (⟨c.toNormedAddCommGroup,
        InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)⟩ :
        Σ n : NormedAddCommGroup L, @InnerProductSpace ℝ L _ n.toSeminormedAddCommGroup) =
        ⟨nL, iL⟩ :=
    Sigma.ext hc (innerProduct_heq _ _ hc HEq.rfl rfl)
  have hreal := core_realization (L := L) (I := I) (M := M) (μ := μ)
  rw [hp] at hreal
  exact hreal B hskew hjac omega homega hweak

end ContinuousLinearMap
