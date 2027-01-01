/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSliceVolumeNormalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundDistances

/-! # Recentring a measured round slice -/
noncomputable section
open Set Filter Topology Metric MeasureTheory DifferentialGeometry Manifold ProbabilityTheory
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal NNReal ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- Axial translation of the geometric cylinder. -/
def roundCenterTranslation (a : ℝ) : RoundCylinder ≃ RoundCylinder where
  toFun y := (y.1,y.2-a)
  invFun y := (y.1,y.2+a)
  left_inv y := by simp
  right_inv y := by simp

theorem continuous_roundCenterTranslation (a : ℝ) : Continuous (roundCenterTranslation a) :=
  continuous_fst.prodMk (continuous_snd.sub continuous_const)

theorem roundCenterTranslation_edist (t : Iio (0 : ℝ)) (a : ℝ) (x y : RoundCylinder) :
    cylinderSliceEDist t (roundCenterTranslation a x) (roundCenterTranslation a y) =
      cylinderSliceEDist t x y := by
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  apply (ENNReal.toReal_eq_toReal_iff' (riemannianEDistOf_ne_top _ _ _)
    (riemannianEDistOf_ne_top _ _ _)).mp
  change roundCylinderLength t _ _ = roundCylinderLength t _ _
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
  change roundCylinderLength t _ _ ^ 2 = roundCylinderLength t _ _ ^ 2
  rw [roundCylinderLength_sq,roundCylinderLength_sq]
  change (sliceRadius t * sphereAngle x.1 y.1)^2 + (x.2-a-(y.2-a))^2 =
    (sliceRadius t * sphereAngle x.1 y.1)^2 + (x.2-y.2)^2
  ring

private theorem gaussian_profile_eq_smul (t : Iio (0 : ℝ)) (C a : ℝ) :
    let v := Real.toNNReal (-2*(t:ℝ))
    (fun y : RoundCylinder => ENNReal.ofReal (C*Real.exp (-((y.2-a)^2/(4*(-(t:ℝ))))))) =
      ENNReal.ofReal (C*Real.sqrt (2*Real.pi*(v:ℝ))) • (fun y => gaussianPDF a v y.2) := by
  let v := Real.toNNReal (-2*(t:ℝ))
  have htv : 0 < -2*(t:ℝ) := by linarith [show (t:ℝ) < 0 from t.2]
  have hv : (v:ℝ) = -2*(t:ℝ) := Real.coe_toNNReal _ htv.le
  have hs : 0 < Real.sqrt (2*Real.pi*(v:ℝ)) := Real.sqrt_pos.mpr (by rw [hv]; positivity)
  funext y
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul' (gaussianPDFReal_nonneg _ _ _)]
  apply congrArg ENNReal.ofReal
  rw [gaussianPDFReal]
  have he : -(y.2-a)^2 / (2*(v:ℝ)) = -((y.2-a)^2/(4 * (-(t:ℝ)))) := by rw [hv]; ring
  rw [he]
  rw [mul_assoc, ← mul_assoc (Real.sqrt (2*Real.pi*(v:ℝ))) _ _,mul_inv_cancel₀ hs.ne',one_mul]

/-- Unit mass fixes the density coefficient in terms of the intrinsic area of the
spherical slice and fixes the complete axial product probability. -/
theorem round_gaussian_volume_normalization
    (t : Iio (0 : ℝ)) (C a : ℝ) (μ : Measure RoundCylinder) [IsProbabilityMeasure μ]
    (h : μ = (nativeBorelMeasure
      (riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric t))).withDensity
        (fun y => ENNReal.ofReal (C * Real.exp (-((y.2 - a) ^ 2 / (4 * (-(t : ℝ)))))))) :
    let v := Real.toNNReal (-2 * (t : ℝ))
    let A := (volume : Measure (Euc 4)).toSphere
    ENNReal.ofReal (C * Real.sqrt (2 * Real.pi * (v : ℝ))) * roundSphereSliceVolume t univ = 1 ∧
      μ = ((A univ)⁻¹ • A).prod (gaussianReal a v) := by
  let A := (volume : Measure (Euc 4)).toSphere
  let η := (A univ)⁻¹ • A
  let : NeZero A := ⟨Measure.toSphere_ne_zero _⟩
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure ((A univ)⁻¹ • A))
  let v := Real.toNNReal (-2*(t:ℝ))
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by linarith [show (t:ℝ) < 0 from t.2])).ne'
  let c := ENNReal.ofReal (C*Real.sqrt (2*Real.pi*(v:ℝ))) * roundSphereSliceVolume t univ
  have hraw : μ = c • η.prod (gaussianReal a v) := by
    rw [h,roundCylinderVolume_eq_prod,gaussian_profile_eq_smul,
      withDensity_smul' _ _ ENNReal.ofReal_ne_top,
      ← prod_withDensity_right (measurable_gaussianPDF _ _),
      ← gaussianReal_of_var_ne_zero _ hv,roundSphereSliceVolume_eq_uniform,
      Measure.prod_smul_left,smul_smul]
  have hc : c = 1 := by
    have hh := congrArg (fun ν : Measure RoundCylinder => ν univ) hraw
    simpa using hh.symm
  rw [hc,one_smul] at hraw
  exact ⟨hc,hraw⟩

/-- Every probability equal to an axial Gaussian profile times the full round
Riemannian volume becomes the specified normalized cylinder law after translation.
The mass-one condition determines the profile's scalar coefficient. -/
theorem map_roundCenterTranslation_of_gaussian_volume
    (t : Iio (0 : ℝ)) (C a : ℝ) (μ : Measure RoundCylinder) [IsProbabilityMeasure μ]
    (h : μ = (nativeBorelMeasure
      (riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric t))).withDensity
        (fun y => ENNReal.ofReal (C * Real.exp (-((y.2 - a) ^ 2 / (4 * (-(t : ℝ)))))))) :
    Measure.map (roundCenterTranslation a) μ = cylinderConjugate t := by
  let A := (volume : Measure (Euc 4)).toSphere
  let η := (A univ)⁻¹ • A
  let v := Real.toNNReal (-2*(t:ℝ))
  have hraw := (round_gaussian_volume_normalization t C a μ h).2
  rw [hraw]
  change Measure.map (Prod.map (id : RoundLink → RoundLink) (· - a)) _ =
    η.prod (gaussianReal 0 v)
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,
    gaussianReal_map_sub_const,sub_self]

end BryantBlueprint.SphericalEnd
