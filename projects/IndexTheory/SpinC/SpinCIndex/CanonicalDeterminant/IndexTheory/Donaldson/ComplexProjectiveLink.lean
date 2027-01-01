/-
Adapted from DifferentialGeometry.Topology.ProjectiveSpace.SphereQuotient,
public repository qinz1yang/differential-geometry, pinned revision
7db0890ae8b8a4803caf7d81b52bf70c072591c5 (Apache-2.0).
The real antipodal quotient is replaced by the actual weight-one complex circle
quotient. Changes and source hashes are recorded in the iteration gauge review.
-/
import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.CPZero
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The genuine complex projective link of a weight-one circle action

The unit sphere of a complex normed space modulo ordinary scalar multiplication
by `Circle` is homeomorphic to the existing `Projectivization ℂ E`, with its
upstream quotient topology. This is the topological carrier needed for a
positive-index reducible link. It does not construct a Seiberg–Witten cone,
its smooth quotient charts, an extending line, or a Chern-number computation.

The zero-projective-dimensional consumer uses the same `ComplexProjectiveZero`
and normalized H₀ class as the already checked boundary obstruction.
-/

noncomputable section
namespace IndexTheory.Donaldson.ComplexProjectiveLink
open Metric Topology DifferentialGeometry.ProjectiveSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual unit spinor sphere with its induced norm topology. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- The circle acts with weight one, rather than the determinant weight two. -/
instance circleSphereMulAction : MulAction Circle (UnitSphere E) :=
  inferInstanceAs (MulAction (sphere (0 : ℂ) 1) (sphere (0 : E) 1))

instance circleSphereContinuousSMul : ContinuousSMul Circle (UnitSphere E) :=
  inferInstanceAs (ContinuousSMul (sphere (0 : ℂ) 1) (sphere (0 : E) 1))

@[simp] theorem circle_smul_coe (z : Circle) (x : UnitSphere E) :
    ((z • x : UnitSphere E) : E) = (z : ℂ) • (x : E) := rfl

omit [NormedSpace ℂ E] in
private theorem unitSphere_ne_zero (x : UnitSphere E) : (x : E) ≠ 0 := by
  intro hx
  have h := mem_sphere_zero_iff_norm.mp x.property
  simp [hx] at h

/-- Projection of the genuine unit sphere to complex projectivization. -/
def projection (x : UnitSphere E) : Projectivization ℂ E :=
  Projectivization.mk ℂ x (unitSphere_ne_zero x)

@[fun_prop] theorem continuous_projection : Continuous (projection (E := E)) :=
  (continuous_mk' ℂ E).comp (continuous_subtype_val.subtype_mk unitSphere_ne_zero)

/-- Normalization uses a positive real length, acting through complex scalars. -/
def normalize (v : {v : E // v ≠ 0}) : UnitSphere E :=
  ⟨((‖(v : E)‖ : ℂ)⁻¹) • (v : E), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property))⟩

@[fun_prop] theorem continuous_normalize : Continuous (normalize (E := E)) := by
  apply Continuous.subtype_mk
  exact (((Complex.continuous_ofReal.comp continuous_subtype_val.norm).inv₀
    (fun v => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property))).smul
      continuous_subtype_val)

@[simp] theorem projection_normalize (v : {v : E // v ≠ 0}) :
    projection (normalize v) = Projectivization.mk' ℂ v := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨((‖(v : E)‖ : ℂ)⁻¹), rfl⟩

/-- Normalizing representatives preserves the actual projective quotient topology. -/
theorem isQuotientMap_projection : IsQuotientMap (projection (E := E)) := by
  apply IsQuotientMap.of_comp continuous_normalize continuous_projection
  have h : projection (E := E) ∘ normalize = Projectivization.mk' ℂ := by
    funext v
    exact projection_normalize v
  rw [h]
  exact isQuotientMap_mk' ℂ E

/-- Equality of complex projective points is precisely the weight-one circle
orbit relation on normalized representatives. -/
theorem projection_eq_iff_orbitRel (x y : UnitSphere E) :
    projection x = projection y ↔ MulAction.orbitRel Circle (UnitSphere E) x y := by
  rw [projection, projection, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have hn := congrArg norm ha
    rw [norm_smul, mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp y.property, mul_one] at hn
    exact ⟨⟨a, mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨(a : ℂ), congrArg Subtype.val ha⟩

/-- The precise orbit quotient used for a reducible's finite-dimensional link. -/
abbrev CircleQuotient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  MulAction.orbitRel.Quotient Circle (UnitSphere E)

/-- The map induced by the actual projectivization projection. -/
def quotientMap : CircleQuotient E → Projectivization ℂ E :=
  Quotient.lift projection (fun x y h => (projection_eq_iff_orbitRel x y).mpr h)

@[simp] theorem quotientMap_mk (x : UnitSphere E) :
    quotientMap (Quotient.mk _ x) = projection x := rfl

theorem quotientMap_bijective : Function.Bijective (quotientMap (E := E)) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with | h x =>
    induction y using Quotient.inductionOn with | h y =>
    exact Quotient.sound ((projection_eq_iff_orbitRel x y).mp h)
  · intro p
    obtain ⟨x, rfl⟩ := isQuotientMap_projection.surjective p
    exact ⟨Quotient.mk _ x, rfl⟩

/-- A homeomorphism of the actual orbit quotient and actual complex projective
space, not an arbitrarily supplied projective model. -/
def quotientHomeomorph : CircleQuotient E ≃ₜ Projectivization ℂ E :=
  (Equiv.ofBijective quotientMap quotientMap_bijective).toHomeomorph (fun U => by
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage,
      ← isQuotientMap_projection.isOpen_preimage]
    rfl)

@[simp] theorem quotientHomeomorph_mk (x : UnitSphere E) :
    quotientHomeomorph (Quotient.mk _ x) = projection x := rfl

/-- The projection is an open quotient, as expected of the actual circle action. -/
theorem isOpenQuotientMap_projection : IsOpenQuotientMap (projection (E := E)) :=
  (quotientHomeomorph (E := E)).isOpenQuotientMap.comp
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Circle) (T := UnitSphere E))

/-- Weight one gives trivial stabilizers on the actual unit sphere. -/
theorem weightOne_free (z : Circle) (x : UnitSphere E) (h : z • x = x) : z = 1 := by
  apply Circle.ext
  apply smul_left_injective ℂ (unitSphere_ne_zero x)
  simpa only [circle_smul_coe, Circle.coe_one, one_smul] using congrArg Subtype.val h

/-- Finite-dimensional kernel spheres supply genuinely compact projective links. -/
theorem compactSpace_projectivization [FiniteDimensional ℂ E] :
    CompactSpace (Projectivization ℂ E) :=
  isQuotientMap_projection.surjective.compactSpace continuous_projection

/-- An actual complex continuous linear change of kernel coordinates induces
the expected projective link homeomorphism. -/
def quotientCoordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) : CircleQuotient E ≃ₜ Projectivization ℂ F :=
  quotientHomeomorph.trans (homeomorphMap e)

@[simp] theorem quotientCoordinates_mk {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) (x : UnitSphere E) :
    quotientCoordinates e (Quotient.mk _ x) =
      Projectivization.mk ℂ (e x) (e.map_ne_zero_iff.mpr (unitSphere_ne_zero x)) := rfl

/-- The rank-one complex kernel gives the existing actual CP⁰ carrier. -/
def zeroLinkHomeomorph : CircleQuotient ℂ ≃ₜ ComplexProjectiveZero :=
  quotientHomeomorph

/-- The edge case is an actual one-point topological quotient. -/
def zeroLinkHomeomorphPoint : CircleQuotient ℂ ≃ₜ PUnit :=
  zeroLinkHomeomorph.trans complexProjectiveZeroHomeomorphPoint

/-- The unit vector one determines the normalized point of the zero-dimensional link. -/
def zeroLinkPoint : CircleQuotient ℂ := Quotient.mk _ ⟨1, by simp⟩

@[simp] theorem zeroLinkHomeomorph_point :
    zeroLinkHomeomorph zeroLinkPoint = complexProjectiveZeroPoint := rfl

theorem zeroLink_eq_point (p : CircleQuotient ℂ) : p = zeroLinkPoint := by
  apply zeroLinkHomeomorph.injective
  exact complexProjectiveZero_eq_point (zeroLinkHomeomorph p)

open DifferentialGeometry.Topology

/-- The normalized singular H₀ class of the actual circle quotient. -/
def zeroLinkClass : integralSingularHomology 0 (CircleQuotient ℂ) :=
  integralZeroChainClass (integralVertexChain zeroLinkPoint)

/-- The quotient homeomorphism preserves the existing normalized CP⁰ class,
not just its unspecified generator up to sign. -/
theorem zeroLinkClass_map :
    integralSingularHomologyMap 0 ⟨zeroLinkHomeomorph, zeroLinkHomeomorph.continuous⟩ zeroLinkClass =
      complexProjectiveZeroClass := by
  rw [zeroLinkClass, integralZeroChainClass_map, integralVertexChain_map]
  rfl

/-- The zeroth power evaluates to one on the actual link when k=1. -/
theorem capPowerEvaluation_zeroLink (a : IntegralH2 (CircleQuotient ℂ)) :
    capPowerEvaluation 0 a zeroLinkClass = 1 :=
  integralZeroAugmentation_vertex zeroLinkPoint

/-- A geometric entire-boundary producer cannot have this normalized circle
quotient as its sole boundary. The producer itself is not assumed to exist. -/
theorem zeroLinkClass_not_connecting {X : Type} [TopologicalSpace X]
    (A : Set X) (f : ContinuousMap (CircleQuotient ℂ) A)
    (w : integralRelativeHomology 1 A) :
    integralRelativeConnecting 0 A w ≠ integralSingularHomologyMap 0 f zeroLinkClass := by
  intro heq
  have hz := capPowerEvaluation_connecting_eq_zero 0 A (0 : IntegralH2 X) w
  rw [heq, ← capPowerEvaluation_natural] at hz
  exact (by decide : (1 : ℤ) ≠ 0) ((capPowerEvaluation_zeroLink _).symm.trans hz)

end IndexTheory.Donaldson.ComplexProjectiveLink
