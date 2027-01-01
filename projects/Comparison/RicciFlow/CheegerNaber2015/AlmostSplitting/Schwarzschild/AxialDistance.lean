/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.DistanceCoordinates
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Exact distances on a bolt line and the native original-ball zero fiber -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Schwarzschild

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def boltLine (e : Direction) (t : ℝ) : chartDomain := toCartesian (boltPoint e t)

@[simp] theorem axial_boltLine (e : Direction) (t : ℝ) : axial (boltLine e t) = t := by
  rw [axial_eq,boltLine,cartesian_left_inv]; rfl

@[simp] theorem cartRadius_boltLine (m : ℝ) (e : Direction) (t : ℝ) :
    cartRadius m (boltLine e t).val = m := by
  rw [← radius_ofCartesian,boltLine,cartesian_left_inv,radius_bolt]

private def baseDirection (e : Direction) : Model := WithLp.toLp 2 (0,e.val)

private theorem boltLine_val (e : Direction) :
    Subtype.val ∘ boltLine e = fun t => Real.exp t • baseDirection e := by
  funext t
  apply (WithLp.equiv 2 (E2 × E3)).injective
  refine Prod.ext ?_ ?_
  · change 0 = Real.exp t • (0 : E2)
    simp
  · rfl

theorem contMDiff_boltLine (e : Direction) : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Model) ∞ (boltLine e) := by
  apply (ContMDiff.subtypeVal_comp_iff chartDomain _).mp
  rw [boltLine_val]
  exact (Real.contDiff_exp.smul contDiff_const).contMDiff

theorem boltLine_velocity (e : Direction) (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) (boltLine e) t 1 = (boltLine e t).val := by
  let γ := boltLine e
  have h := mfderiv_comp t ((contMDiff_subtype_val (I := 𝓘(ℝ,Model)) (U := chartDomain)
    (n := ∞)).mdifferentiableAt (by simp)) ((contMDiff_boltLine e).mdifferentiableAt (by simp))
  have hh := congrArg (fun L => L (1 : ℝ)) h
  change mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) (Subtype.val ∘ γ) t 1 =
    mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Model) Subtype.val (γ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ,Model) γ t 1) at hh
  rw [mfderiv_subtype_val_apply (I := 𝓘(ℝ,Model)) chartDomain] at hh
  rw [← hh,show Subtype.val ∘ γ = _ from boltLine_val e,mfderiv_eq_fderiv]
  have hd := ((Real.hasDerivAt_exp t).smul_const (baseDirection e)).hasFDerivAt.fderiv
  rw [hd]
  change (1 : ℝ) • (Real.exp t • baseDirection e) = _
  rw [one_smul]
  exact (congrFun (boltLine_val e) t).symm

theorem boltLine_unit_speed {m : ℝ} (hm : 0 < m) (e : Direction) (t : ℝ) :
    (metric m hm).inner (boltLine e t) (boltLine e t).val (boltLine e t).val = 1 := by
  let z := boltLine e t
  have hP : planeL z.val = 0 := rfl
  have hs : 0 < polarSq z.val := z.property
  have hY : ⟪polarL z.val, polarL z.val⟫ = polarSq z.val := rfl
  change (metric m hm).inner z z.val z.val = 1
  rw [metric_inner,cartMetricField_apply,hP,hY]
  simp only [inner_zero_right,mul_zero,zero_add]
  field_simp; ring

/-- Each fixed spherical point of the bolt carries an original-distance
isometric copy of the real axis. -/
theorem boltLine_riemannianEDist {m : ℝ} (hm : 0 < m) (e : Direction) (a b : ℝ) :
    riemannianEDistOf (metric m hm) (boltLine e a) (boltLine e b) = ENNReal.ofReal |a - b| := by
  apply le_antisymm
  · have h := Geometry.riemannian_curve_edist_le_of_speed_bound (metric m hm)
      (C := 1) ((contMDiff_boltLine e).of_le (by decide)) (fun t => ?_) a b
    · simpa [edist_dist,Real.dist_eq] using h
    · erw [boltLine_velocity e t,boltLine_unit_speed hm e t,Real.sqrt_one]
      rfl
  · simpa only [axial_boltLine] using axial_dist_lower hm (boltLine e a) (boltLine e b)

theorem ball_subset_cylinder {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction)
    {z : chartDomain} (hz : z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)) :
    ofCartesian z ∈ cylinder m := by
  change riemannianEDistOf _ _ _ < ENNReal.ofReal (1 / 4) at hz
  have ha := (axial_dist_lower hm (boltLine e 0) z).trans_lt hz
  have hr := (radius_dist_lower hm (boltLine e 0) z).trans_lt hz
  rw [axial_boltLine,zero_sub,abs_neg,axial_eq] at ha
  rw [cartRadius_boltLine,← radius_ofCartesian] at hr
  have ha' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp ha
  have hr' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mp hr
  exact ⟨by linarith [(abs_lt.mp hr').1],ha'.le⟩

theorem zero_fiber_on_riemannian_ball {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e : Direction) :
    {z ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4) | cartTuple m e z = 0} =
      {boltLine e 0} := by
  ext z
  constructor
  · intro ⟨hz,hu⟩
    exact (cartTuple_eq_zero_iff hm (by linarith) e z (ball_subset_cylinder hm hm₁ e hz)).mp hu
  · rintro rfl
    exact ⟨by change riemannianEDistOf _ _ _ < ENNReal.ofReal (1 / 4)
              rw [riemannianEDistOf_self]; norm_num, by simp [boltLine,cartTuple_bolt hm]⟩

end DifferentialGeometry.Schwarzschild
