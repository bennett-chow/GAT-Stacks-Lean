import Continuation.SignatureOrientedSimplex.Diffeomorph
import Continuation.SignatureOrientedSimplex.Maps
import Continuation.SignatureOrientedSimplex.Translation
import Continuation.SignatureOrientationDerivative.Transition

/-! An actual positive parameter chart and its normalized integral simplex coordinates. -/

noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.OrientedBallLocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

def partialHomeomorph (ψ : OrientedBallParam m o) :
    OpenPartialHomeomorph (Fin (m + 1) → ℝ) M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (ψ.injOn.toPartialEquiv ψ.toFun ψ.domain)
    ψ.contMDiffOn.continuousOn
    (by
      change IsOpenMap (fun x : ψ.domainOpens => (ψ.diffeomorph x : M))
      exact ψ.imageOpens.isOpen.isOpenMap_subtype_val.comp ψ.diffeomorph.toHomeomorph.isOpenMap)
    ψ.isOpen_domain

theorem partialHomeomorph_apply (ψ : OrientedBallParam m o) (x : Fin (m + 1) → ℝ) :
    partialHomeomorph ψ x = ψ.toFun x := rfl

theorem partialHomeomorph_source (ψ : OrientedBallParam m o) :
    (partialHomeomorph ψ).source = ψ.domain := rfl

theorem partialHomeomorph_target (ψ : OrientedBallParam m o) :
    (partialHomeomorph ψ).target = ψ.toFun '' ψ.domain := rfl

end IndexTheory.SpinCIndex.OrientedBallLocalHomology

namespace IndexTheory.SpinCIndex.OrientedParamDifferential
open OrientedBallLocalHomology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

theorem partialHomeomorph_symm_apply (ψ : OrientedBallParam m o) (x : ψ.imageOpens) :
    (partialHomeomorph ψ).symm x = (ψ.diffeomorph.symm x : Fin (m + 1) → ℝ) := by
  apply ψ.injOn
  · exact (partialHomeomorph ψ).map_target x.property
  · exact (ψ.diffeomorph.symm x).property
  · change (partialHomeomorph ψ) ((partialHomeomorph ψ).symm x) = _
    rw [(partialHomeomorph ψ).right_inv x.property, ψ.toFun_diffeomorph_symm]

theorem contMDiffOn_partialHomeomorph_symm (ψ : OrientedBallParam m o) :
    ContMDiffOn I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (partialHomeomorph ψ).symm ψ.imageOpens := by
  intro x hx
  have hs : ContMDiff I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun z : ψ.imageOpens => (ψ.diffeomorph.symm z : Fin (m + 1) → ℝ)) :=
    contMDiff_subtype_val.comp ψ.diffeomorph.symm.contMDiff
  have heq : (fun z : ψ.imageOpens => (partialHomeomorph ψ).symm z) =
      (fun z : ψ.imageOpens => (ψ.diffeomorph.symm z : Fin (m + 1) → ℝ)) :=
    funext (partialHomeomorph_symm_apply ψ)
  have hs' : ContMDiffAt I 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun z : ψ.imageOpens => (partialHomeomorph ψ).symm z) ⟨x, hx⟩ := by
    rw [heq]
    exact hs.contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hs').contMDiffWithinAt

end IndexTheory.SpinCIndex.OrientedParamDifferential

namespace IndexTheory.SpinCIndex.IntegralParamOrientation
open OrientedBallLocalHomology OrientedParamDifferential LocalHomologyTransition
open IntegralModelSimplex IntegralRelativeSimplexMap IntegralSmoothRelativeSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

private theorem inverse_simplex_faces_avoid (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    ∀ (i : Fin (m + 2)) t, ((tauSimplex (m + 1)).face i).1 t ∈
      ({(partialHomeomorph ψ).symm x}ᶜ : Set _) := by
  intro i t h
  apply hσ i t
  change ψ.toFun (tauMap (m + 1) (faceMap i t)) = x
  change tauMap (m + 1) (faceMap i t) = (partialHomeomorph ψ).symm x at h
  rw [h]
  exact (partialHomeomorph ψ).right_inv hx

theorem localHomologyInverseMap_simplexClass [T1Space M] (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    (integralLocalHomologyOpenPartialHomeomorphIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
      (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ) =
      integralSmoothRelativeClass (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) m
        ({(partialHomeomorph ψ).symm x}ᶜ : Set _) (tauSimplex (m + 1))
        (inverse_simplex_faces_avoid ψ x hx hσ) := by
  apply integralSmoothRelativeClass_localMap m (partialHomeomorph ψ).symm
    (contMDiffOn_partialHomeomorph_symm ψ)
  · intro t
    exact ⟨tauMap (m + 1) t, ψ.tauMap_mem t t.2, rfl⟩
  · intro t
    exact ((partialHomeomorph ψ).left_inv (ψ.tauMap_mem t t.2)).symm

theorem normalizedInverseMap_simplexClass [T1Space M] (ψ : OrientedBallParam m o)
    (x : M) (hx : x ∈ ψ.imageOpens)
    (hnorm : ‖(partialHomeomorph ψ).symm x‖ < 1 / ((m : ℝ) + 1))
    (hσ : ∀ (i : Fin (m + 2)) t, (ψ.simplex.face i).1 t ∈ ({x}ᶜ : Set M)) :
    (normalizedLocalHomologyIso (m + 1) (partialHomeomorph ψ).symm x hx).hom.hom
      (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ) =
      integralModelSimplex m := by
  change integralRelativeHomologyMap (m + 1)
    (ContinuousMap.ofClass (Homeomorph.subRight ((partialHomeomorph ψ).symm x)))
    (fun _ hz => sub_ne_zero.mpr hz)
      ((integralLocalHomologyOpenPartialHomeomorphIso (m + 1)
        (partialHomeomorph ψ).symm x hx).hom.hom
        (integralSmoothRelativeClass (I := I) m ({x}ᶜ : Set M) ψ.simplex hσ)) = _
  rw [localHomologyInverseMap_simplexClass]
  exact integralModelPointSimplex_translation m ((partialHomeomorph ψ).symm x) hnorm

end IndexTheory.SpinCIndex.IntegralParamOrientation
