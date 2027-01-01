import IndexTheory.Index.CircleCoordinateBundle
import IndexTheory.Index.PhysicalPhaseTransition

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalPrincipalBundle
open Set Topology Bundle
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (A × E)) (u : E) [act : MulAction Circle S] [ContinuousSMul Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hn : ∀ x : S, u+x.val.2≠0)

/-- Actual bounded complex functionals evaluated on the physical spinor. -/
def coordinate (ℓ : E →L[ℂ] ℂ) : C(S,ℂ) :=
  ⟨fun x => ℓ (u+x.val.2),ℓ.continuous.comp (continuous_const.add continuous_subtype_val.snd)⟩

omit [ContinuousSMul Circle S] in
include ha in
theorem coordinate_equivariant : ∀ (ℓ : E →L[ℂ] ℂ) (z : Circle) x,
    coordinate S u ℓ (z • x)=(z:ℂ)*coordinate S u ℓ x := by
  intro ℓ z x
  change ℓ (u+(z • x).val.2)=(z:ℂ)*ℓ (u+x.val.2)
  rw [ha]
  have he : u+(UniversalCircle4.shiftCircle u z x.val).2=(z:ℂ) • (u+x.val.2) := by
    dsimp [UniversalCircle4.shiftCircle]
    abel
  rw [he,map_smul,smul_eq_mul]

omit act [ContinuousSMul Circle S] in
include hn in
/-- Genuine Hahn–Banach coordinates cover every actual nonzero physical
spinor; no chosen dimension or nonempty manifold is assumed. -/
theorem coordinate_cover : ∀ x : S, ∃ ℓ : E →L[ℂ] ℂ, coordinate S u ℓ x≠0 := by
  intro x
  obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℂ (u+x.val.2) (norm_ne_zero_iff.mpr (hn x))
  refine ⟨ℓ,?_⟩
  change ℓ (u+x.val.2)≠0
  rw [hℓ]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x))

omit [ContinuousSMul Circle S] in
include ha hn in
theorem freeAction : IsCancelSMul Circle S :=
  CircleCoordinateBundle.freeAction (coordinate S u) (coordinate_equivariant S u ha)
    (coordinate_cover S u hn)

/-- A principal-circle fiber bundle on the literal original physical quotient,
constructed from actual phase charts and the original total-space topology. -/
@[instance_reducible] def fiberBundle : FiberBundle Circle (OrbitPrincipalFiber.Fiber (X := S)) :=
  CircleCoordinateBundle.fiberBundle (coordinate S u) (coordinate_equivariant S u ha)
    (coordinate_cover S u hn)

/-- The principal laws and torsors are proved from the physical action and
nonzero spinors. They are not additional geometric hypotheses. -/
theorem principalBundle :
    let := freeAction S u ha hn
    let := fiberBundle S u ha hn
    Bundle.IsPrincipalBundle (OrbitPrincipalFiber.Fiber (X := S)) :=
  CircleCoordinateBundle.principalBundle (coordinate S u) (coordinate_equivariant S u ha)
    (coordinate_cover S u hn)

omit [ContinuousSMul Circle S] in
include ha in
/-- On every actual functional-nonzero patch the principal phase section is
LITERALLY the already accepted physical normalization map. -/
theorem phaseSlice_eq_normalize (ℓ : E →L[ℂ] ℂ) (x : S) (hx : ℓ (u+x.val.2)≠0) :
    (CircleCoordinatePrincipal.phaseSlice (coordinate S u) ℓ x).val=
      PhysicalPhaseTransition.normalize u ℓ x.val := by
  have hp : IndexTheory.Donaldson.ComplexHopfAtlas.phase (ℓ (u+x.val.2))=
      CirclePhaseSlice.phase ⟨ℓ (u+x.val.2),hx⟩ := by
    apply Circle.ext
    exact IndexTheory.Donaldson.ComplexHopfAtlas.phase_coe hx
  change ((IndexTheory.Donaldson.ComplexHopfAtlas.phase (ℓ (u+x.val.2)))⁻¹ • x).val=_
  rw [ha,hp]
  exact (PhysicalPhaseTransition.normalize_eq_shift u ℓ hx).symm

end IndexTheory.Index.PhysicalPrincipalBundle
#lint- only unusedArguments simpNF synTaut
