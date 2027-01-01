/- Original cap-normalized class and scalar map definitions;
only scalar invariance proof replaced by genuine punctured-path homotopy.
This removes the unused general real determinant-sign theorem and its large closure. -/
module
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalCapDuality
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalVanishing
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The original normalized local complex Thom class and scalar invariance -/

@[expose] public section

noncomputable section
namespace IndexTheory.Index.ComplexLocalThomClass

open Set Topology
open DifferentialGeometry.Topology

-- Reuse the integer actions fixed by the accepted cap construction.
attribute [local instance] absolute_capIntegerComm absolute_capIntegerLinearModule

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
      (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
        normalizedClass localGenerator) = 1 :=
  localClassEquiv_normalizedClass

/-- Cap normalization at the actual singular vertex at the origin. -/
theorem cap_normalizedClass_eq_vertex :
    integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 normalizedClass localGenerator =
      integralZeroChainClass (integralVertexChain (0 : ℂ)) := by
  apply (integralConnectedZeroAugmentationEquiv (X := ℂ)).injective
  exact augmentation_cap_normalizedClass.trans
    (integralZeroAugmentation_vertex (0 : ℂ)).symm

/-- The augmentation condition determines the original relative class uniquely. -/
theorem eq_normalizedClass_iff (a : integralRelativeCohomology 2 puncturedPlane) :
    a = normalizedClass ↔ integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0 a localGenerator) = 1 := by
  rw [← localClassEquiv.injective.eq_iff, localClassEquiv_normalizedClass]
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

theorem scalarEquiv_mapsTo_punctured (z : ℂ) (hz : z ≠ 0) :
    MapsTo (scalarEquiv z hz) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) := by
  intro w hw
  change z * w ≠ 0
  exact mul_ne_zero hz hw

/-- Nonzero complex scalar changes induce the identity on the original relative group.
The proof uses a path in the punctured plane and the original connecting map. -/
theorem scalarEquiv_integralRelativeCohomologyMap (z : ℂ) (hz : z ≠ 0) :
    integralRelativeCohomologyMap 2
      (ContinuousMap.ofClass ((scalarEquiv z hz).restrictScalars ℝ))
      (scalarEquiv_mapsTo_punctured z hz) = LinearMap.id := by
  let : PathConnectedSpace puncturedPlane :=
    puncturedSpace_pathConnected_of_finrank ℂ (by simp)
  let p : Path (⟨z, hz⟩ : puncturedPlane) ⟨1, one_ne_zero⟩ :=
    PathConnectedSpace.somePath _ _
  let f := ContinuousMap.ofClass ((scalarEquiv z hz).restrictScalars ℝ)
  let g := ContinuousMap.id ℂ
  have hf : MapsTo f puncturedPlane puncturedPlane := scalarEquiv_mapsTo_punctured z hz
  have hg : MapsTo g puncturedPlane puncturedPlane := fun _ h => h
  have H : (singularPairRestriction f hf).Homotopy (singularPairRestriction g hg) :=
    { toFun := fun q => ⟨(p q.1).val * q.2.val,
        mul_ne_zero (p q.1).property q.2.property⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp (p.continuous.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := by
        intro w
        apply Subtype.ext
        change (p 0).val * w.val = z * w.val
        rw [p.source]
      map_one_left := by
        intro w
        apply Subtype.ext
        change (p 1).val * w.val = w.val
        rw [p.target]
        exact one_mul _ }
  have hs := (integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    1 (by decide) puncturedPlane).surjective
  have hm := integralSingularCohomologyMap_eq_of_homotopic ⟨H⟩ 1
  have he : integralRelativeCohomologyMap 2 f hf = integralRelativeCohomologyMap 2 g hg := by
    apply LinearMap.ext
    intro α
    obtain ⟨β, rfl⟩ := hs α
    have h₁ := LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1 f hf) β
    have h₂ := LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1 g hg) β
    rw [hm] at h₁
    exact h₁.trans h₂.symm
  exact he.trans (integralRelativeCohomologyMap_id 2 puncturedPlane)

/-- The unchanged actual normalized local class is fixed by every nonzero scalar. -/
theorem normalizedClass_invariant_complex_scalar (z : ℂ) (hz : z ≠ 0) :
    integralRelativeCohomologyMap 2
      (ContinuousMap.ofClass ((scalarEquiv z hz).restrictScalars ℝ))
      (scalarEquiv_mapsTo_punctured z hz) normalizedClass = normalizedClass := by
  rw [scalarEquiv_integralRelativeCohomologyMap]
  rfl

end IndexTheory.Index.ComplexLocalThomClass
