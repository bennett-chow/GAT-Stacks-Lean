import Continuation.SignatureOrientedSimplex.OrientedBall
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent

/-! The given oriented ball parametrization is a diffeomorphism between its open sets. -/
noncomputable section
open Manifold DifferentialGeometry Set TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham.OrientedBallParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

/-- The open domain of an oriented ball parametrization. -/
def domainOpens : Opens (Fin (m + 1) → ℝ) := ⟨ψ.domain, ψ.isOpen_domain⟩

/-- The open image of an oriented ball parametrization. -/
def imageOpens : Opens M :=
  ⟨ψ.toFun '' ψ.domain, ψ.isOpen_image _ (Subset.refl _) ψ.isOpen_domain⟩

private def restrictedMap : ψ.domainOpens → ψ.imageOpens :=
  fun x => ⟨ψ.toFun x, x, x.property, rfl⟩

private theorem contMDiff_restrictedMap :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) I ∞ ψ.restrictedMap := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact ψ.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.property)

private theorem mfderiv_restrictedMap (x : ψ.domainOpens) :
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.restrictedMap x =
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun (x : Fin (m + 1) → ℝ) := by
  let J := 𝓘(ℝ, Fin (m+1) → ℝ)
  have hψ : MDifferentiableAt J I ψ.toFun (x : Fin (m+1) → ℝ) :=
    ((ψ.contMDiffOn _ x.2).contMDiffAt (ψ.isOpen_domain.mem_nhds x.2)).mdifferentiableAt
      (by simp)
  have hleft := mfderiv_comp (I := J) (I' := I) (I'' := I) x
    (g := (Subtype.val : ψ.imageOpens → M)) (f := ψ.restrictedMap)
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    (ψ.contMDiff_restrictedMap.mdifferentiableAt (by simp))
  have hright := mfderiv_comp (I := J) (I' := J) (I'' := I) x
    (g := ψ.toFun) (f := (Subtype.val : ψ.domainOpens → _))
    hψ (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  rw [TauCeti.Manifold.mfderiv_subtype_val] at hleft hright
  exact hleft.symm.trans hright

private theorem bijective_restrictedMap : Function.Bijective ψ.restrictedMap := by
  constructor
  · intro x y h
    exact Subtype.ext (ψ.injOn x.property y.property (congrArg Subtype.val h))
  · rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem isLocalDiffeomorph_restrictedMap :
    IsLocalDiffeomorph 𝓘(ℝ, Fin (m + 1) → ℝ) I ∞ ψ.restrictedMap := by
  intro x
  obtain ⟨A, hA, -⟩ := ψ.orientation_eq x x.property
  let A' : (Fin (m + 1) → ℝ) ≃L[ℝ] E := A
  have heq : A'.toContinuousLinearMap =
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.restrictedMap x := by
    rw [mfderiv_restrictedMap]
    ext v
    exact hA v
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq ψ.contMDiff_restrictedMap.contMDiffOn
    isOpen_univ (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) heq

/-- The parametrization as a diffeomorphism onto its actual open image. -/
def diffeomorph : ψ.domainOpens ≃ₘ⟮𝓘(ℝ, Fin (m + 1) → ℝ), I⟯ ψ.imageOpens :=
  ψ.isLocalDiffeomorph_restrictedMap.diffeomorphOfBijective ψ.bijective_restrictedMap

@[simp] theorem diffeomorph_apply (x : ψ.domainOpens) :
    (ψ.diffeomorph x : M) = ψ.toFun x := rfl

@[simp] theorem toFun_diffeomorph_symm (y : ψ.imageOpens) :
    ψ.toFun (ψ.diffeomorph.symm y) = (y : M) :=
  congrArg Subtype.val (ψ.diffeomorph.apply_symm_apply y)

theorem mfderiv_diffeomorph (x : ψ.domainOpens) :
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.diffeomorph x =
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun (x : Fin (m + 1) → ℝ) :=
  ψ.mfderiv_restrictedMap x

end IndexTheory.DeRham.OrientedBallParam
