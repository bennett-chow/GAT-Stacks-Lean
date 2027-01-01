import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.IteratedCapEvaluation
import DifferentialGeometry.Topology.ProjectiveSpace.Topology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty

/-!
# The genuine complex projective zero-space and its normalized H₀ class

The carrier is mathlib's projectivization of the one-dimensional complex vector
space ℂ, with the upstream quotient topology. No higher-dimensional Chern-class
normalization or geometric boundary-fundamental-class theorem is asserted here.
-/
noncomputable section
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology

/-- Actual complex projective zero-space with its quotient topology. -/
abbrev ComplexProjectiveZero := Projectivization ℂ ℂ

/-- The point represented by the nonzero complex number one. -/
def complexProjectiveZeroPoint : ComplexProjectiveZero :=
  Projectivization.mk ℂ 1 one_ne_zero

/-- Every nonzero vector of a complex line spans the same projective point. -/
theorem complexProjectiveZero_eq_point (p : ComplexProjectiveZero) :
    p = complexProjectiveZeroPoint := by
  induction p using Projectivization.ind with
  | h v hv =>
    exact (Projectivization.mk_eq_mk_iff' ℂ v 1 hv one_ne_zero).mpr ⟨v, by simp⟩

instance complexProjectiveZeroUnique : Unique ComplexProjectiveZero where
  default := complexProjectiveZeroPoint
  uniq := complexProjectiveZero_eq_point

/-- The quotient topology really gives the one-point space. -/
def complexProjectiveZeroHomeomorphPoint : ComplexProjectiveZero ≃ₜ PUnit :=
  Homeomorph.homeomorphOfUnique _ _

instance complexProjectiveZeroPathConnected : PathConnectedSpace ComplexProjectiveZero where
  nonempty := ⟨complexProjectiveZeroPoint⟩
  joined x y := by
    have h : x = y := Subsingleton.elim _ _
    subst y
    exact Joined.refl x

/-- The actual positive point class in integral singular homology. -/
def complexProjectiveZeroClass : integralSingularHomology 0 ComplexProjectiveZero :=
  integralZeroChainClass (integralVertexChain complexProjectiveZeroPoint)

/-- This is the existing augmentation, with its inverse supplied by connected H₀. -/
def complexProjectiveZeroAugmentationEquiv :
    integralSingularHomology 0 ComplexProjectiveZero ≃ₗ[ℤ] ℤ :=
  integralConnectedZeroAugmentationEquiv

@[simp] theorem complexProjectiveZeroClass_augmentation :
    integralZeroAugmentation complexProjectiveZeroClass = 1 :=
  integralZeroAugmentation_vertex complexProjectiveZeroPoint

/-- Its sign is normalized, rather than choosing an unspecified generator. -/
theorem complexProjectiveZeroClass_generator :
    Function.Bijective (fun z : ℤ => z • complexProjectiveZeroClass) := by
  have h : (fun z : ℤ => z • complexProjectiveZeroClass) =
      complexProjectiveZeroAugmentationEquiv.symm := by
    funext z
    apply complexProjectiveZeroAugmentationEquiv.injective
    change integralZeroAugmentation (z • complexProjectiveZeroClass) = _
    rw [map_zsmul, complexProjectiveZeroClass_augmentation]
    simp
  rw [h]
  exact complexProjectiveZeroAugmentationEquiv.symm.bijective

/-- The same class is a local generator at every point, by the actual map to
relative singular homology. Thus its normalization is a fundamental-class
normalization, rather than only an abstract copy of ℤ. -/
theorem complexProjectiveZeroClass_localGenerator (p : ComplexProjectiveZero) :
    Function.Bijective (fun z : ℤ => z •
      integralAbsoluteToRelative 0 ({p}ᶜ : Set ComplexProjectiveZero)
        complexProjectiveZeroClass) := by
  have hp : ({p}ᶜ : Set ComplexProjectiveZero) = ∅ := by
    ext q
    simp [Subsingleton.elim q p]
  rw [hp]
  have hfun : (fun z : ℤ => z • integralAbsoluteToRelative 0 (∅ : Set ComplexProjectiveZero)
      complexProjectiveZeroClass) =
      (fun z : ℤ => integralAbsoluteToRelative 0 (∅ : Set ComplexProjectiveZero)
        (z • complexProjectiveZeroClass)) := by
    funext z
    rw [map_zsmul]
  rw [hfun]
  exact (integralAbsoluteToRelativeEmptyEquiv 0 ComplexProjectiveZero).bijective.comp
    complexProjectiveZeroClass_generator

/-- The projective-space normalization needed when the complex kernel has dimension one:
the zeroth cap power has value one on the actual normalized CP⁰ class. -/
theorem capPowerEvaluation_complexProjectiveZero (a : IntegralH2 ComplexProjectiveZero) :
    capPowerEvaluation 0 a complexProjectiveZeroClass = 1 :=
  complexProjectiveZeroClass_augmentation

/-- An actual image of this positive point class cannot be a relative connecting
class. Applying this to a geometric boundary still requires identifying the
entire oriented boundary as that image. -/
theorem complexProjectiveZeroClass_not_connecting {X : Type} [TopologicalSpace X]
    (A : Set X) (f : ContinuousMap ComplexProjectiveZero A)
    (w : integralRelativeHomology 1 A) :
    integralRelativeConnecting 0 A w ≠
      integralSingularHomologyMap 0 f complexProjectiveZeroClass := by
  intro heq
  have hz := capPowerEvaluation_connecting_eq_zero 0 A (0 : IntegralH2 X) w
  rw [heq, ← capPowerEvaluation_natural] at hz
  exact (by decide : (1 : ℤ) ≠ 0) ((capPowerEvaluation_complexProjectiveZero _).symm.trans hz)

end IndexTheory.Donaldson
