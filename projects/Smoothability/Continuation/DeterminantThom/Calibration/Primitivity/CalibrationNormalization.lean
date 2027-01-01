import Continuation.DeterminantThom.Calibration.Primitivity.EuclideanPrimitivity
import Continuation.DeterminantThom.Calibration.ComplexCalibrationCanonical

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
open CategoryTheory Set Module DifferentialGeometry.Topology
open IndexTheory.SpinCIndex IntegralEuclideanModelSimplex IntegralPositiveFundamentalClass4
namespace SpinCIndexProComplexCalibration

theorem positiveGenerator_bijective :
    Function.Bijective (fun z : ℤ => z • positiveGenerator) := by
  simpa only [Function.comp_def, map_zsmul, positiveGenerator] using
    complexModelIso.bijective.comp (integralEuclideanModelSimplex_generator 1)


theorem calibrationSign_eq_one_or_neg_one : calibrationSign = 1 ∨ calibrationSign = -1 := by
  obtain ⟨z, hz⟩ := positiveGenerator_bijective.surjective
    IndexTheory.Index.ComplexLocalThomClass.localGenerator
  have h := congrArg (integralEuclideanLocalTopZeroEquiv ℂ 0 (by simp)) hz
  simp only [map_zsmul, IndexTheory.Index.ComplexLocalThomClass.localGenerator,
    LinearEquiv.apply_symm_apply] at h
  change z * calibrationSign = 1 at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by simpa only [mul_comm] using h)

theorem calibrationSign_mul_self : calibrationSign * calibrationSign = 1 := by
  rcases calibrationSign_eq_one_or_neg_one with h | h <;> rw [h] <;> norm_num


theorem positiveThomClass_cap_positiveGenerator :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute
        IndexTheory.Index.ComplexLocalThomClass.puncturedPlane 2 0
        positiveThomClass positiveGenerator) = 1 := by
  rw [positiveGenerator_eq_signed_original]
  rcases calibrationSign_eq_one_or_neg_one with h | h
  · simpa only [positiveThomClass, h, one_smul] using
      IndexTheory.Index.ComplexLocalThomClass.augmentation_cap_normalizedClass
  · unfold positiveThomClass
    rw [h]
    rw [neg_one_zsmul, neg_one_zsmul]
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using
      IndexTheory.Index.ComplexLocalThomClass.augmentation_cap_normalizedClass

theorem augmentation_cap_positiveGenerator
    (a : integralRelativeCohomology 2 IndexTheory.Index.ComplexLocalThomClass.puncturedPlane) :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute
        IndexTheory.Index.ComplexLocalThomClass.puncturedPlane 2 0
        a positiveGenerator) = calibrationSign *
          IndexTheory.Index.ComplexLocalThomClass.localClassEquiv a := by
  rw [positiveGenerator_eq_signed_original]
  simp only [map_zsmul, zsmul_eq_mul, Int.cast_id,
    IndexTheory.Index.ComplexLocalThomClass.localClassEquiv_apply]

theorem positiveThomClass_unique
    (a : integralRelativeCohomology 2 IndexTheory.Index.ComplexLocalThomClass.puncturedPlane) :
    integralZeroAugmentation
      (integralRelativeCohomologyCapToAbsolute
        IndexTheory.Index.ComplexLocalThomClass.puncturedPlane 2 0
        a positiveGenerator) = 1 ↔ a = positiveThomClass := by
  constructor
  · intro h
    rw [augmentation_cap_positiveGenerator] at h
    have hh := congrArg (fun z : ℤ => calibrationSign * z) h
    rw [← mul_assoc, calibrationSign_mul_self, one_mul, mul_one] at hh
    apply IndexTheory.Index.ComplexLocalThomClass.localClassEquiv.injective
    simpa only [positiveThomClass, map_zsmul,
      IndexTheory.Index.ComplexLocalThomClass.localClassEquiv_normalizedClass,
      zsmul_eq_mul, Int.cast_id, mul_one] using hh
  · intro h
    rw [h]
    exact positiveThomClass_cap_positiveGenerator

theorem positiveThomClass_invariant_complex_scalar (z : ℂ) (hz : z ≠ 0) :
    integralRelativeCohomologyMap 2
      (ContinuousMap.ofClass ((IndexTheory.Index.ComplexLocalThomClass.scalarEquiv z
        hz).restrictScalars ℝ))
      (IndexTheory.Index.ComplexLocalThomClass.scalarEquiv_mapsTo_punctured z hz)
      positiveThomClass = positiveThomClass := by
  simp only [positiveThomClass, map_zsmul,
    IndexTheory.Index.ComplexLocalThomClass.normalizedClass_invariant_complex_scalar]

end SpinCIndexProComplexCalibration
