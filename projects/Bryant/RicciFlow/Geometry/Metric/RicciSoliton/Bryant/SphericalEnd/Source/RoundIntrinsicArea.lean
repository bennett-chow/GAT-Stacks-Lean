/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundPolarVolumeMap
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ModelEntropy
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import RicciFlow.Geometry.Measure.EuclideanVolumeApplication

/-! # Total intrinsic Riemannian area of the round three-sphere -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry Manifold Function
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal ContDiff NNReal Topology
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ,ℝ)
/-- The time at which the spherical factor has radius one. -/
def unitSphereTime : Iio (0 : ℝ) := ⟨-1/4, by norm_num⟩

private theorem roundPolarMap_image_half :
    roundPolarMap '' (univ ×ˢ Iic (0 : ℝ)) = closedBall (0 : Euc 4) 1 \ {0} := by
  ext x
  constructor
  · rintro ⟨⟨p,s⟩,⟨_,hs⟩,rfl⟩
    have hn : ‖roundPolarMap (p,s)‖ = Real.exp s := by
      simp only [roundPolarMap,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_eq_of_mem_sphere,mul_one]
    refine ⟨?_,?_⟩
    · simpa only [mem_closedBall_zero_iff,hn,Real.exp_le_one_iff] using (show s ≤ 0 from hs)
    · exact fun he => (Real.exp_pos s).ne' (hn.symm.trans (norm_eq_zero.mpr he))
  · rintro ⟨hx,hz⟩
    obtain ⟨p,hp,he⟩ := (euclideanPolarMap_bijOn (E := Euc 4)).surjOn hz
    have hp' : 0 < p.2 := hp
    have hle : p.2 ≤ 1 := by
      rw [← euclideanPolarMap_norm_of_pos hp',he]
      exact mem_closedBall_zero_iff.mp hx
    refine ⟨(p.1,Real.log p.2),⟨mem_univ _,Real.log_nonpos hp'.le hle⟩,?_⟩
    simpa only [roundPolarMap,euclideanPolarMap,Real.exp_log hp'] using he

private theorem integral_radial_logDensity :
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (4*x)))) (Iic 0) = 1/4 := by
  rw [withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 4) 0)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    integral_exp_mul_Iic (by norm_num : (0:ℝ) < 4)]
  norm_num
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 4)]
  norm_num

/-- In the unit round metric the angular Riemannian measure and the angular Haar measure
give the same total mass. The polar-coordinate computation uses the punctured unit ball
and the Euclidean metric rather than an arbitrary normalization of spherical measure. -/
theorem roundSphereSliceVolume_unit_eq_polar :
    roundSphereSliceVolume unitSphereTime univ = (volume : Measure (Euc 4)).toSphere univ := by
  let A : Set RoundCylinder := univ ×ˢ Iic (0 : ℝ)
  have hA : @MeasurableSet _ (borel RoundCylinder) A := by
    let : MeasurableSpace RoundCylinder := borel RoundCylinder
    let : BorelSpace RoundCylinder := ⟨rfl⟩
    exact (isClosed_univ.prod isClosed_Iic).measurableSet
  have hn := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (conformalMetric unitRoundCylinder roundLogRadius) (euclideanMetric (E := Euc 4)) roundPolarMap
    roundPolarMap_localDiffeomorph roundPolarMap_injective roundPolarMap_conformal hA
  have hunit : unitRoundCylinder = cylinderSliceMetric unitSphereTime := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [cylinderSliceMetric_inner,unitRoundCylinder,Metric.cylinderMetric_inner]
    norm_num [unitSphereTime]
  have hvol : (nativeBorelMeasure (riemannianVolumeMeasure Ic RoundCylinder
      (conformalMetric unitRoundCylinder roundLogRadius)) : Measure RoundCylinder) =
      (roundSphereSliceVolume unitSphereTime).prod
        (volume.withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (4*x)))) := by
    rw [riemannianVolumeMeasure_conformalMetric,nativeBorelMeasure_withDensity,hunit,
      roundCylinderVolume_eq_prod,prod_withDensity_right (by fun_prop)]
    congr 1
    funext x
    simp [Module.finrank_prod,roundLogRadius]
  have hval := congrArg (fun m : Measure RoundCylinder => m A) hvol
  rw [nativeBorelMeasure_apply] at hval
  rw [hval] at hn
  dsimp only [A] at hn
  rw [Measure.prod_prod,integral_radial_logDensity,roundPolarMap_image_half,
    riemannianVolumeMeasure_euclideanMetric_apply (m := inferInstance)
      (closedBall (0 : Euc 4) 1 \ {0}),measure_sdiff_null (measure_singleton _)] at hn
  have hb : volume (closedBall (0 : Euc 4) 1) = volume (ball (0 : Euc 4) 1) := by
    rw [InnerProductSpace.volume_closedBall,InnerProductSpace.volume_ball]
  rw [hb] at hn
  rw [Measure.toSphere_apply_univ]
  simp only [Euc,finrank_euclideanSpace_fin,Nat.cast_ofNat]
  calc
    _ = 4 * (roundSphereSliceVolume unitSphereTime univ * (1/4)) := by
      rw [mul_left_comm,one_div,ENNReal.mul_inv_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0)
        (by norm_num : (4:ℝ≥0∞) ≠ ⊤),mul_one]
    _ = _ := congrArg (4 * ·) hn

/-- The intrinsic Riemannian area at every negative time, with the time-dependent
spherical scaling used in the pointed Nash density. -/
theorem roundSphereSliceVolume_real_univ (t : Iio (0 : ℝ)) :
    (roundSphereSliceVolume t).real univ = √(-4 * (t : ℝ)) ^ 3 * (2 * Real.pi ^ 2) := by
  let g := roundMetric (E := Euc 4) (n := 3)
  have hscale (s : Iio (0 : ℝ)) : (roundSphereSliceVolume s).real univ =
      √(-4*(s:ℝ))^3 * (riemannianVolumeMeasure (𝓡 3) RoundLink g).real univ := by
    rw [Measure.real_def]
    change (nativeBorelMeasure (riemannianVolumeMeasure (𝓡 3) RoundLink (roundSphereSliceMetric s))
      univ).toReal = _
    rw [nativeBorelMeasure_apply,roundSphereSliceMetric,volume_scaleMetric]
    simp only [finrank_euclideanSpace_fin,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rfl
  have hunit := congrArg ENNReal.toReal roundSphereSliceVolume_unit_eq_polar
  change (roundSphereSliceVolume unitSphereTime).real univ =
    ((volume : Measure (Euc 4)).toSphere).real univ at hunit
  rw [hscale,polar_area_sphere_three] at hunit
  norm_num [unitSphereTime] at hunit
  rw [hscale,hunit]

end BryantBlueprint.SphericalEnd
