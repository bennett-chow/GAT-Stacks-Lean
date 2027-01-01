import IndexTheory.DeRham.SmoothLocalHomology
import IndexTheory.Topology.ModelOrientation
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Diffeomorphisms associated to oriented ball parametrizations

An oriented ball parametrization has an invertible differential on its domain.
The manifold inverse-function theorem therefore promotes its restriction to a
diffeomorphism onto its open image, preserving the specified orientation.
-/

noncomputable section
open Manifold DifferentialGeometry Set TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham.OrientedBallParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

/-- The open domain of an oriented ball parametrization. -/
def domainOpens : Opens (Fin (m + 1) → ℝ) := ⟨ψ.domain, ψ.isOpen_domain⟩

/-- The open image of an oriented ball parametrization. -/
def imageOpens : Opens M :=
  ⟨ψ.toFun '' ψ.domain, ψ.isOpen_image _ (Subset.refl _) ψ.isOpen_domain⟩

private def restrictedMap : ψ.domainOpens → ψ.imageOpens :=
  fun x => ⟨ψ.toFun x, x, x.property, rfl⟩

omit [I.Boundaryless] in
private theorem contMDiff_restrictedMap :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) I ∞ ψ.restrictedMap := by
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact ψ.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x => x.property)

omit [I.Boundaryless] in
private theorem mfderiv_restrictedMap (x : ψ.domainOpens) :
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.restrictedMap x =
      mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.toFun (x : Fin (m + 1) → ℝ) := by
  rw [← mfderiv_subtypeVal_comp ψ.restrictedMap x]
  exact mfderiv_restrict_open ψ.toFun ψ.domainOpens x

omit [I.Boundaryless] in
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
  apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    ψ.restrictedMap ψ.contMDiff_restrictedMap.contMDiffOn isOpen_univ x (mem_univ x) A'
  rw [heq]
  exact (ψ.contMDiff_restrictedMap.mdifferentiable (by simp) x).hasMFDerivAt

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

/-- The associated diffeomorphism carries the standard orientation to the
given manifold orientation. -/
theorem diffeomorph_preservesOrientation :
    ψ.diffeomorph.preservesOrientation
      ((ManifoldOrientation.modelSpace (Pi.basisFun ℝ (Fin (m + 1))).orientation
        (by simp)).restrictOpen ψ.domainOpens)
      (o.restrictOpen ψ.imageOpens) := by
  intro x
  obtain ⟨A, hA, ho⟩ := ψ.orientation_eq x x.property
  have hlin : (ψ.diffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
      A.toLinearEquiv := by
    ext v
    change mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) I ψ.diffeomorph x v = A v
    rw [ψ.mfderiv_diffeomorph]
    exact (hA v).symm
  change Orientation.map (Fin (m + 1)) _ (Pi.basisFun ℝ (Fin (m + 1))).orientation =
    o.orientation (ψ.toFun x)
  rw [hlin]
  exact ho

/-- The image equation retains the ambient sets through the subtype
diffeomorphism. -/
theorem image_diffeomorph_preimage (s : Set (Fin (m + 1) → ℝ)) :
    (Subtype.val : ψ.imageOpens → M) ''
        (ψ.diffeomorph '' ((Subtype.val : ψ.domainOpens → (Fin (m + 1) → ℝ)) ⁻¹' s)) =
      ψ.toFun '' (s ∩ ψ.domain) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hx, x.property⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
    exact ⟨ψ.diffeomorph ⟨x, hxd⟩, ⟨⟨x, hxd⟩, hx, rfl⟩, rfl⟩

end IndexTheory.DeRham.OrientedBallParam
