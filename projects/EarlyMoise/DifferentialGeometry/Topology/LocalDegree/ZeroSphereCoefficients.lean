import DifferentialGeometry.Topology.Homology.Reduced.PointClasses
import DifferentialGeometry.Topology.LocalDegree.SphereGenerator
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DifferentialGeometry.LocalDegree

open DifferentialGeometry.Homology

theorem realZeroSphereReducedHomologyEquiv_pointDifference :
    realZeroSphereReducedHomologyEquiv
      (reducedSingularPointDifference (ModuleCat.of ℤ ℤ) (TopCat.of ZeroSphere)
        zeroSpherePositive zeroSphereNegative 1) = zeroSphereGenerator := by
  apply Subtype.ext
  have h := congr($(reducedSingularPointDifference_zeroIso (ModuleCat.of ℤ ℤ)
    (TopCat.of ZeroSphere) zeroSpherePositive zeroSphereNegative) (1 : ℤ))
  simpa [Preadditive.sub_comp, ι_singularZeroProjection, realZeroSphereReducedHomologyEquiv,
    zeroSphereGenerator, zeroSphereClass] using! h


theorem euclideanSphereTopGenerator_zero_coefficient_comparison
    {R : ModuleCat ℤ} (φ : ModuleCat.of ℤ ℤ ⟶ R) :
    reducedSingularHomologyMap R
        (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0
        (reducedSingularHomologyCoefficientMap φ (TopCat.of (EuclideanSphere 0)) 0
          (euclideanSphereTopGenerator 0)) =
      reducedSingularPointDifference R (TopCat.of ZeroSphere)
        zeroSpherePositive zeroSphereNegative (φ 1) := by
  have hgenerator : reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0
      (euclideanSphereTopGenerator 0) =
    reducedSingularPointDifference (ModuleCat.of ℤ ℤ) (TopCat.of ZeroSphere)
      zeroSpherePositive zeroSphereNegative 1 :=
    realZeroSphereReducedHomologyEquiv.injective
      (euclideanSphereTopGenerator_zero_comparison.trans
        realZeroSphereReducedHomologyEquiv_pointDifference.symm)
  have hnatural := (congr($(reducedSingularHomologyCoefficientMap_naturality φ
    (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0)
      (euclideanSphereTopGenerator 0))).symm
  have hpoints := congr($(reducedSingularPointDifference_coefficient_naturality
    (TopCat.of ZeroSphere) zeroSpherePositive zeroSphereNegative φ) (1 : ℤ))
  change _ = reducedSingularHomologyCoefficientMap φ (TopCat.of ZeroSphere) 0
    (reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
      (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0
      (euclideanSphereTopGenerator 0)) at hnatural
  rw [hgenerator] at hnatural
  exact hnatural.trans hpoints

private theorem zeroSphere_not_joined : ¬ Joined zeroSpherePositive zeroSphereNegative := by
  have : Finite ZeroSphere := by
    unfold ZeroSphere
    rw [Real.sphere_eq_pair 0 (by norm_num)]
    infer_instance
  rintro ⟨p⟩
  have h : zeroSpherePositive = zeroSphereNegative := by
    simpa using TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
  have hreal := congrArg Subtype.val h
  norm_num [zeroSpherePositive, zeroSphereNegative] at hreal

theorem euclideanSphereTopGenerator_zero_coefficient_ne_zero
    {R : ModuleCat ℤ} (φ : ModuleCat.of ℤ ℤ ⟶ R) (hφ : φ 1 ≠ 0) :
    reducedSingularHomologyCoefficientMap φ (TopCat.of (EuclideanSphere 0)) 0
      (euclideanSphereTopGenerator 0) ≠ 0 := by
  intro h
  have hnonzero := reducedSingularPointDifference_ne_zero R (TopCat.of ZeroSphere)
    zeroSpherePositive zeroSphereNegative zeroSphere_not_joined hφ
  apply hnonzero
  rw [← euclideanSphereTopGenerator_zero_coefficient_comparison φ, h]
  exact map_zero (reducedSingularHomologyMap R
    (TopCat.ofHom euclideanZeroSphereHomeomorphReal.toHomotopyEquiv.toFun) 0).hom

theorem euclideanSphereTopGenerator_zero_mod_two_ne_zero :
    reducedSingularHomologyCoefficientMap
      (ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap)
      (TopCat.of (EuclideanSphere 0)) 0 (euclideanSphereTopGenerator 0) ≠ 0 := by
  apply euclideanSphereTopGenerator_zero_coefficient_ne_zero
  exact one_ne_zero

end DifferentialGeometry.LocalDegree
