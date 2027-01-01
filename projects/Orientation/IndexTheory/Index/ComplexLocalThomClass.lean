import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalCapDuality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# A normalized local complex-line class on the original relative carriers

The local homology generator is explicitly the inverse of `1` under the pinned
Euclidean local-homology equivalence. The relative cohomology class is determined
by capping with that generator and then applying the actual zero-dimensional
augmentation. No analytic orientation calibration or global Thom class is claimed.
-/

noncomputable section
namespace IndexTheory.Index.ComplexLocalThomClass

open Set Topology
open DifferentialGeometry.Topology

-- Use the same integer module actions as the original bilinear cap construction.
private local instance integerComm (M : Type*) [AddCommGroup M] [h : Module ℤ M] :
    @SMulCommClass ℤ ℤ M h.toSMul h.toSMul :=
  @smulCommClass_self ℤ M inferInstance h.toMulAction

private local instance integerLinearModule (M N : Type*)
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N] :
    Module ℤ (M →ₗ[ℤ] N) := LinearMap.module

/-- The actual complement of the origin in the complex line. -/
abbrev puncturedPlane : Set ℂ := {0}ᶜ

/-- The specified generator of the original local integral homology carrier. -/
def localGenerator : integralRelativeHomology 2 puncturedPlane :=
  (integralEuclideanLocalTopZeroEquiv ℂ 0 (by simp)).symm 1

/-- Cap with the specified generator is an actual integral linear equivalence. -/
def localCapEquiv : integralRelativeCohomology 2 puncturedPlane ≃ₗ[ℤ]
    integralSingularHomology 0 ℂ :=
  LinearEquiv.ofBijective
    ((integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0).flip localGenerator)
    (integralEuclideanLocalTopZeroEquiv_cap_bijective 0 ℂ (by simp))

@[simp] theorem localCapEquiv_apply (a : integralRelativeCohomology 2 puncturedPlane) :
    localCapEquiv a =
      integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 a localGenerator := rfl

/-- This is cap followed by the original augmentation, not an arbitrary cohomology basis. -/
def localClassEquiv : integralRelativeCohomology 2 puncturedPlane ≃ₗ[ℤ] ℤ :=
  localCapEquiv.trans (integralConnectedZeroAugmentationEquiv (X := ℂ))

@[simp] theorem localClassEquiv_apply (a : integralRelativeCohomology 2 puncturedPlane) :
    localClassEquiv a = integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 a localGenerator) := rfl

/-- The local relative class normalized against the explicitly specified generator. -/
def normalizedClass : integralRelativeCohomology 2 puncturedPlane := localClassEquiv.symm 1

theorem localClassEquiv_normalizedClass : localClassEquiv normalizedClass = 1 :=
  localClassEquiv.apply_symm_apply 1

/-- The normalization takes place in actual `H₀`, with its canonical augmentation. -/
theorem cap_normalizedClass :
    integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 normalizedClass localGenerator =
      (integralConnectedZeroAugmentationEquiv (X := ℂ)).symm 1 := by
  apply (integralConnectedZeroAugmentationEquiv (X := ℂ)).injective
  exact localClassEquiv_normalizedClass.trans
    ((integralConnectedZeroAugmentationEquiv (X := ℂ)).apply_symm_apply 1).symm

@[simp] theorem augmentation_cap_normalizedClass :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 normalizedClass localGenerator) = 1 :=
  localClassEquiv_normalizedClass

/-- Cap normalization at the actual singular vertex at the origin. -/
theorem cap_normalizedClass_eq_vertex :
    integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 normalizedClass localGenerator =
      integralZeroChainClass (integralVertexChain (0 : ℂ)) := by
  apply (integralConnectedZeroAugmentationEquiv (X := ℂ)).injective
  exact augmentation_cap_normalizedClass.trans (integralZeroAugmentation_vertex (0 : ℂ)).symm

/-- The augmentation condition determines the original relative class uniquely. -/
theorem eq_normalizedClass_iff (a : integralRelativeCohomology 2 puncturedPlane) :
    a = normalizedClass ↔ integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 a localGenerator) = 1 := by
  rw [← localClassEquiv.injective.eq_iff, localClassEquiv_normalizedClass]
  rfl

/-- A linear equivalence of the real plane defines an actual self-map of the punctured pair. -/
theorem linearEquiv_mapsTo_punctured (A : ℂ ≃L[ℝ] ℂ) :
    MapsTo A puncturedPlane puncturedPlane :=
  fun _ hx h => hx (A.injective (h.trans (map_zero A).symm))

/-- Positive real determinant acts as the identity on the original local homology. -/
theorem relativeHomologyMap_eq_id_of_det_pos (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.toLinearMap) :
    integralRelativeHomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A) =
      LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign A
  rw [Complex.finrank_real_complex] at h
  simpa [sign_pos hA] using h

/-- In particular the explicitly chosen local generator is preserved. -/
theorem localGenerator_invariant_of_det_pos (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.toLinearMap) :
    integralRelativeHomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A)
      localGenerator = localGenerator := by
  rw [relativeHomologyMap_eq_id_of_det_pos A hA]
  rfl

/-- Cap and augmentation are natural under a positive-determinant change of the local frame. -/
theorem localClassEquiv_invariant_of_det_pos (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.toLinearMap)
    (a : integralRelativeCohomology 2 puncturedPlane) :
    localClassEquiv
      (integralRelativeCohomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A) a) =
      localClassEquiv a := by
  have hcap := integralRelativeCohomologyCapToAbsolute_natural 2 0 (toContinuousMap A)
    (linearEquiv_mapsTo_punctured A) a localGenerator
  have haug := congrArg integralZeroAugmentation hcap
  rw [localGenerator_invariant_of_det_pos A hA] at haug
  have hnat := LinearMap.congr_fun (integralZeroAugmentation_natural (toContinuousMap A))
    (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
      (integralRelativeCohomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A) a)
      localGenerator)
  exact hnat.symm.trans haug

/-- The whole original degree-two relative cohomology map is the identity. -/
theorem relativeCohomologyMap_eq_id_of_det_pos (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.toLinearMap) :
    integralRelativeCohomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A) =
      LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply localClassEquiv.injective
  exact localClassEquiv_invariant_of_det_pos A hA a

/-- Naturality of the actual cap pairing gives invariance of the normalized local class. -/
theorem normalizedClass_invariant_of_det_pos (A : ℂ ≃L[ℝ] ℂ)
    (hA : 0 < LinearMap.det A.toLinearMap) :
    integralRelativeCohomologyMap 2 (toContinuousMap A) (linearEquiv_mapsTo_punctured A)
      normalizedClass = normalizedClass := by
  rw [relativeCohomologyMap_eq_id_of_det_pos A hA]
  rfl

/-- The normalized local class is a genuine nonzero generator. -/
theorem normalizedClass_ne_zero : normalizedClass ≠ 0 := by
  intro hz
  have h := localClassEquiv_normalizedClass
  rw [hz, map_zero] at h
  exact zero_ne_one h

theorem localClassEquiv_smul_normalizedClass (a : integralRelativeCohomology 2 puncturedPlane) :
    localClassEquiv a • normalizedClass = a := by
  apply localClassEquiv.injective
  rw [map_zsmul, localClassEquiv_normalizedClass]
  simp


def scalarEquiv (z : ℂ) (hz : z ≠ 0) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 z hz)

@[simp] theorem scalarEquiv_apply (z : ℂ) (hz : z ≠ 0) (w : ℂ) :
    scalarEquiv z hz w = z * w := rfl

/-- The real determinant of nonzero complex multiplication is its squared complex norm. -/
theorem scalarEquiv_real_det (z : ℂ) (hz : z ≠ 0) :
    LinearMap.det ((scalarEquiv z hz).restrictScalars ℝ).toLinearMap = Complex.normSq z := by
  change LinearMap.det ((scalarEquiv z hz).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_ring]
  simp

theorem scalarEquiv_real_det_pos (z : ℂ) (hz : z ≠ 0) :
    0 < LinearMap.det ((scalarEquiv z hz).restrictScalars ℝ).toLinearMap := by
  rw [scalarEquiv_real_det]
  exact Complex.normSq_pos.mpr hz

theorem scalarEquiv_mapsTo_punctured (z : ℂ) (hz : z ≠ 0) :
    MapsTo (scalarEquiv z hz) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := by
  intro w hw
  change z * w ≠ 0
  exact mul_ne_zero hz hw

/-- On the original degree-two integral relative homology, complex multiplication acts trivially. -/
theorem scalarEquiv_integralRelativeHomologyMap (z : ℂ) (hz : z ≠ 0) :
    integralRelativeHomologyMap 2
      (toContinuousMap ((scalarEquiv z hz).restrictScalars ℝ))
      (scalarEquiv_mapsTo_punctured z hz) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign
    ((scalarEquiv z hz).restrictScalars ℝ)
  rw [Complex.finrank_real_complex] at h
  simpa only [scalarEquiv_real_det,
    sign_pos (Complex.normSq_pos.mpr hz), SignType.coe_one, one_smul] using h


/-- Every nonzero complex change of frame fixes the actual normalized local class. -/
theorem normalizedClass_invariant_complex_scalar (z : ℂ) (hz : z ≠ 0) :
    integralRelativeCohomologyMap 2
      (toContinuousMap ((scalarEquiv z hz).restrictScalars ℝ))
      (scalarEquiv_mapsTo_punctured z hz) normalizedClass = normalizedClass :=
  normalizedClass_invariant_of_det_pos ((scalarEquiv z hz).restrictScalars ℝ)
    (scalarEquiv_real_det_pos z hz)

/-- Complex scalar changes act trivially on the whole original local cohomology group. -/
theorem scalarEquiv_integralRelativeCohomologyMap (z : ℂ) (hz : z ≠ 0) :
    integralRelativeCohomologyMap 2
      (toContinuousMap ((scalarEquiv z hz).restrictScalars ℝ))
      (scalarEquiv_mapsTo_punctured z hz) = LinearMap.id :=
  relativeCohomologyMap_eq_id_of_det_pos ((scalarEquiv z hz).restrictScalars ℝ)
    (scalarEquiv_real_det_pos z hz)

end IndexTheory.Index.ComplexLocalThomClass
