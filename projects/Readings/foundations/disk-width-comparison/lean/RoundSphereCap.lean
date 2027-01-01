/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.AreaBridge
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-!
# Round caps as disk competitors

We compute the induced round metric, its disk integral and the upper bound for each rim.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace RicciFlow.Poincare.RoundCap

abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev V4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0:V4) 1
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [V4]⟩

def den (k : ℝ) (z : ℂ) : ℝ := 1 + k^2 * (z.re^2 + z.im^2)

theorem den_pos (k : ℝ) (z : ℂ) : 0 < den k z := by
  unfold den
  positivity

/-- Inverse stereographic projection on a disk whose plane radius is k. -/
def cap (k : ℝ) (z : ℂ) : V3 :=
  WithLp.toLp 2 ![2*k*z.re/den k z,2*k*z.im/den k z,2/den k z - 1]

theorem norm_cap (k : ℝ) (z : ℂ) : ‖cap k z‖ = 1 := by
  have hn := EuclideanSpace.real_norm_sq_eq (cap k z)
  rw [Fin.sum_univ_three] at hn
  simp only [cap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hn
  have he : (2*k*z.re/den k z)^2 + (2*k*z.im/den k z)^2 + (2/den k z-1)^2 = 1 := by
    field_simp [(den_pos k z).ne']
    unfold den
    ring
  change ‖cap k z‖^2 =
    (2*k*z.re/den k z)^2 + (2*k*z.im/den k z)^2 + (2/den k z-1)^2 at hn
  nlinarith [norm_nonneg (cap k z)]

def radialPair (z v : ℂ) : ℝ := z.re*v.re+z.im*v.im

def coordVel (k : ℝ) (z v : ℂ) : V3 :=
  let q := den k z
  let d := 2*k^2*radialPair z v
  WithLp.toLp 2 ![(2*k*v.re*q-2*k*z.re*d)/q^2,
    (2*k*v.im*q-2*k*z.im*d)/q^2, -2*d/q^2]

theorem cap_smooth (k : ℝ) : ContDiff ℝ ∞ (cap k) := by
  change ContDiff ℝ ∞ (fun z : ℂ => WithLp.toLp 2 _)
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hd : ContDiff ℝ ∞ (den k) := by unfold den; fun_prop
  have hn (z : ℂ) : den k z ≠ 0 := (den_pos k z).ne'
  fin_cases i
  · exact (contDiff_const.mul hr).fun_div hd hn
  · exact (contDiff_const.mul hi).fun_div hd hn
  · exact (contDiff_const.fun_div hd hn).sub contDiff_const

private theorem cap_deriv_line (k : ℝ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => cap k (z + t • v)) (coordVel k z v) 0 := by
  let x : ℝ → ℝ := fun t => z.re+t*v.re
  let y : ℝ → ℝ := fun t => z.im+t*v.im
  have dx : HasDerivAt x v.re 0 := by
    simpa [x] using ((hasDerivAt_id (0:ℝ)).mul_const v.re).const_add z.re
  have dy : HasDerivAt y v.im 0 := by
    simpa [y] using ((hasDerivAt_id (0:ℝ)).mul_const v.im).const_add z.im
  let q : ℝ → ℝ := fun t => 1+k^2*(x t^2+y t^2)
  have dq : HasDerivAt q (2*k^2*radialPair z v) 0 := by
    convert (((dx.fun_pow 2).add (dy.fun_pow 2)).const_mul (k^2)).const_add 1 using 1
    dsimp [x,y,radialPair]
    ring
  have hq : q 0 = den k z := by simp [q,x,y,den]
  have hn : q 0 ≠ 0 := hq.trans_ne (den_pos k z).ne'
  have dh := ((dx.const_mul (2*k)).fun_div dq hn)
  have dv := ((dy.const_mul (2*k)).fun_div dq hn)
  have dw := (((hasDerivAt_const (0:ℝ) (2:ℝ)).fun_div dq hn).sub_const 1)
  let f : ℝ → Fin 3 → ℝ := fun t => ![2*k*x t/q t,2*k*y t/q t,2/q t-1]
  let dp := 2*k^2*radialPair z v
  let velocity : Fin 3 → ℝ := ![(2*k*v.re*q 0 - 2*k*x 0*dp)/(q 0)^2,
    (2*k*v.im*q 0 - 2*k*y 0*dp)/(q 0)^2, -2*dp/(q 0)^2]
  have hf : HasDerivAt f velocity 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact dh
    · exact dv
    · simpa [velocity,dp,f] using dw
  have hall := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f 0)).comp_hasDerivAt 0 hf
  simpa [Function.comp_def,f,velocity,dp,q,x,y,cap,den,coordVel,Complex.add_re,Complex.add_im,
    Complex.real_smul,Complex.mul_re,Complex.mul_im] using hall

-- BEGIN READER cap_differential
theorem cap_differential (k : ℝ) (z v : ℂ) :
    fderiv ℝ (cap k) z v = coordVel k z v := by
  have hpath : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have h : HasFDerivAt (cap k) (fderiv ℝ (cap k) z) z :=
    ((cap_smooth k).differentiable (by decide : (∞ : ℕ∞ω) ≠ 0) z).hasFDerivAt
  have hzero : z + (0:ℝ) • v = z := by simp
  have h' : HasFDerivAt (cap k) (fderiv ℝ (cap k) z) (z + (0:ℝ) • v) := hzero.symm ▸ h
  have hh := h'.comp_hasDerivAt 0 hpath
  simpa using hh.unique (cap_deriv_line k z v)
-- END READER cap_differential

theorem cap_speed (k : ℝ) (z v : ℂ) :
    ‖fderiv ℝ (cap k) z v‖^2 = (2*k/den k z)^2 * ‖v‖^2 := by
  rw [cap_differential, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm]
  simp only [coordVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Complex.normSq_apply]
  change ((2*k*v.re*den k z-2*k*z.re*(2*k^2*radialPair z v))/(den k z)^2)^2 +
    ((2*k*v.im*den k z-2*k*z.im*(2*k^2*radialPair z v))/(den k z)^2)^2 +
    (-2*(2*k^2*radialPair z v)/(den k z)^2)^2 =
    (2*k/den k z)^2 * (v.re*v.re+v.im*v.im)
  field_simp [(den_pos k z).ne']
  unfold den radialPair
  ring

theorem cap_inner (k : ℝ) (z v w : ℂ) :
    inner ℝ (fderiv ℝ (cap k) z v) (fderiv ℝ (cap k) z w) =
      (2*k/den k z)^2 * inner ℝ v w := by
  have h := cap_speed k z (v+w)
  rw [map_add, norm_add_sq_real, norm_add_sq_real, cap_speed k z v, cap_speed k z w] at h
  linear_combination h/2

/-- The cap in a great two-sphere of the round three-sphere. -/
def capOnSphere (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) (z : ℂ) : S3 :=
  ⟨L (cap k z), mem_sphere_zero_iff_norm.mpr ((L.norm_map _).trans (norm_cap k z))⟩

theorem capOnSphere_smooth (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (capOnSphere L k) := by
  exact ContMDiff.codRestrict_sphere (n := 3)
    ((L.toContinuousLinearMap.contDiff.comp (cap_smooth k)).contMDiff) _

private theorem ambient_tangent (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) (z v : ℂ) :
    dIncl (n := 3) (capOnSphere L k z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (capOnSphere L k) z v) = L (fderiv ℝ (cap k) z v) := by
  have hc := (capOnSphere_smooth L k).contMDiffAt.mdifferentiableAt
    (by decide : (∞ : ℕ∞ω) ≠ 0) (x := z)
  have hi := (contMDiff_coe_sphere (n := 3) (E := V4)).contMDiffAt.mdifferentiableAt
    (by decide : (∞ : ℕ∞ω) ≠ 0) (x := capOnSphere L k z)
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, V4))
    (f := capOnSphere L k) (g := ((↑) : S3 → V4)) z hi hc v
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ (L ∘ cap k) z v = _ at h
  have fd := L.toContinuousLinearMap.hasFDerivAt.comp z
    ((cap_smooth k).differentiable (by decide : (∞ : ℕ∞ω) ≠ 0) z).hasFDerivAt
  have hfd : fderiv ℝ (L ∘ cap k) z v = L (fderiv ℝ (cap k) z v) :=
    congrArg (fun A : ℂ →L[ℝ] V4 => A v) fd.fderiv
  exact h.symm.trans hfd

-- BEGIN READER cap_metric
theorem cap_metric (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) (z v w : ℂ) :
    (roundMetric (E := V4) (n := 3)).inner (capOnSphere L k z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (capOnSphere L k) z v)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (capOnSphere L k) z w) =
    (2*k/den k z)^2 * inner ℝ v w := by
  rw [roundMetric_inner, ambient_tangent, ambient_tangent, L.inner_map_map, cap_inner]
-- END READER cap_metric

-- BEGIN READER cap_density
theorem cap_density (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) (z : ℂ) :
    riemannianAreaDensity (roundMetric (E := V4) (n := 3)) (capOnSphere L k) z =
      (2*k/den k z)^2 := by
  unfold riemannianAreaDensity tangentTwoJacobian
  rw [cap_metric,cap_metric,cap_metric]
  simp only [inner_self_eq_norm_sq_to_K, norm_one, one_pow, mul_one,
    Complex.norm_I, Complex.inner, map_one, Complex.I_re, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  rw [← sq, Real.sqrt_sq (sq_nonneg _)]
-- END READER cap_density

private def radial (k r : ℝ) : ℝ := (2*k/(1+k^2*r^2))^2

private theorem radial_integral (k : ℝ) :
    (∫ r in (0:ℝ)..1, r*radial k r) = 2*k^2/(1+k^2) := by
  let f := fun r : ℝ => 2-2/(1+k^2*r^2)
  have hn (r : ℝ) : (1+k^2*r^2) ≠ 0 := by positivity
  have hd (r : ℝ) : HasDerivAt f (r*radial k r) r := by
    have dq := (((hasDerivAt_id r).fun_pow 2).const_mul (k^2)).const_add 1
    have dh := (hasDerivAt_const r (2 : ℝ)).fun_div dq (hn r)
    apply ((hasDerivAt_const r (2 : ℝ)).sub dh).congr_deriv
    dsimp [radial]
    field_simp [hn r]
    ring
  have hcont : Continuous (fun r : ℝ => r*radial k r) := by unfold radial; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun r _ => hd r)
    (hcont.intervalIntegrable 0 1)]
  dsimp [f]
  field_simp [hn 1]
  ring

-- BEGIN READER cap_area
theorem cap_area (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :
    riemannianArea (roundMetric (E := V4) (n := 3)) (capOnSphere L k)
      (Metric.closedBall (0:ℂ) 1) = 4*Real.pi*k^2/(1+k^2) := by
  let f : ℝ → ℝ := (Iic (1:ℝ)).indicator (radial k)
  have hin : (fun z : ℂ => (Metric.closedBall (0:ℂ) 1).indicator
      (riemannianAreaDensity (roundMetric (E := V4) (n := 3)) (capOnSphere L k)) z) =
      fun z => f ‖z‖ := by
    funext z
    by_cases hz : ‖z‖ ≤ 1
    · have hm : z ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr hz
      rw [Set.indicator_of_mem hm, cap_density]
      dsimp [f]
      rw [Set.indicator_of_mem (s := Iic (1:ℝ)) hz]
      have he : z.re^2 + z.im^2 = ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      simp [radial,den,he]
    · have hm : z ∉ Metric.closedBall (0:ℂ) 1 := fun h => hz (mem_closedBall_zero_iff.mp h)
      rw [Set.indicator_of_notMem hm]
      exact (Set.indicator_of_notMem (s := Iic (1:ℝ)) hz (radial k)).symm
  have hvol : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real_def, NNReal.coe_real_pi]
  have hprod : (fun r : ℝ => r*f r) = (Iic (1:ℝ)).indicator (fun r => r*radial k r) := by
    funext r; by_cases hr : r ≤ 1 <;> simp [f,Set.indicator,hr]
  have hfi : (∫ r in Ioi (0:ℝ), r * f r) = 2*k^2/(1+k^2) := by
    rw [hprod,integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have he : Iic (1:ℝ) ∩ Ioi 0 = Ioc 0 1 := by ext r; simp [and_comm]
    rw [he, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1), radial_integral]
  unfold riemannianArea
  rw [←integral_indicator Metric.isClosed_closedBall.measurableSet,hin,
    integral_fun_norm_addHaar volume f, hvol, Complex.finrank_real_complex]
  norm_num [smul_eq_mul] at *
  rw [hfi]
  ring
-- END READER cap_area

abbrev unitMetric := roundMetric (E := V4) (n := 3)

/-- The cap is an admissible Lipschitz disk for the same metric used in the width. -/
def filling (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) : LipschitzDisk unitMetric := by
  let u : C(Disk, S3) := ⟨fun z => capOnSphere L k z,
    (capOnSphere_smooth L k).continuous.comp continuous_subtype_val⟩
  have hext : SmoothDiskExtension u (capOnSphere L k) :=
    ⟨fun _ => rfl, univ, isOpen_univ, subset_univ _, (capOnSphere_smooth L k).contMDiffOn⟩
  exact ⟨u, hext.lipschitz unitMetric⟩

-- BEGIN READER filling_area
theorem filling_area (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :
    diskArea unitMetric (filling L k).map = 4*Real.pi*k^2/(1+k^2) := by
  rw [diskArea_eq_riemannianDiskArea]
  exact (riemannianDiskArea_eq_of_extension unitMetric (filling L k).map (capOnSphere L k)
    (fun _ => rfl)).trans (cap_area L k)
-- END READER filling_area

def rimLoop (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :=
  DifferentialGeometry.Topology.diskTrace (filling L k).map

theorem rim_leastArea_le (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :
    leastArea unitMetric (rimLoop L k)
      (DifferentialGeometry.Topology.diskTrace_nullhomotopic (filling L k).map)
      ((filling L k).isLipschitz_trace unitMetric _ (fun _ => rfl)) ≤
      4*Real.pi*k^2/(1+k^2) := by
  exact (leastArea_le_competitor unitMetric (rimLoop L k) _ _ ⟨filling L k, fun _ => rfl⟩).trans_eq
    (filling_area L k)

def capHeight (k : ℝ) := (1-k^2)/(1+k^2)

-- BEGIN READER rim_height
theorem rim_height (k : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    cap k z 2 = capHeight k := by
  have hn := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hn
  have h : z.re^2 + z.im^2 = 1 := by nlinarith
  change 2/den k z - 1 = _
  simp only [den,h,mul_one,capHeight]
  field_simp
  ring
-- END READER rim_height

theorem cap_area_from_height (L : V3 →ₗᵢ[ℝ] V4) (k : ℝ) :
    diskArea unitMetric (filling L k).map = 2*Real.pi*(1-capHeight k) := by
  rw [filling_area,capHeight]
  field_simp
  ring

/-- The direction cosines of a latitude determine its planar stereographic radius. -/
theorem latitude_coefficients {b c : ℝ} (hc : 0 ≤ c) (hu : b ^ 2 + c ^ 2 = 1) :
    capHeight (b/(1+c)) = c ∧ 2*(b/(1+c))/(1+(b/(1+c))^2) = b := by
  have hn : 0 < 1+c := by linarith
  have hd : 0 < 1 + (b/(1+c))^2 := by positivity
  constructor
  · unfold capHeight
    field_simp [hd.ne',hn.ne']
    linear_combination -(1+c)*hu
  · field_simp [hd.ne',hn.ne']
    linear_combination -b*hu

-- BEGIN READER leastArea_at_latitude
theorem leastArea_at_latitude (L : V3 →ₗᵢ[ℝ] V4) {b c : ℝ} (hc : 0 ≤ c)
    (hu : b ^ 2 + c ^ 2 = 1) :
    let k := b/(1+c)
    leastArea unitMetric (rimLoop L k)
      (DifferentialGeometry.Topology.diskTrace_nullhomotopic (filling L k).map)
      ((filling L k).isLipschitz_trace unitMetric _ (fun _ => rfl)) ≤
      2*Real.pi*(1-c) := by
  dsimp only
  have ha := (filling_area L (b/(1+c))).symm.trans (cap_area_from_height L (b/(1+c)))
  rw [(latitude_coefficients hc hu).1] at ha
  exact (rim_leastArea_le L _).trans_eq ha
-- END READER leastArea_at_latitude

end RicciFlow.Poincare.RoundCap

#print axioms RicciFlow.Poincare.RoundCap.cap_differential
#print axioms RicciFlow.Poincare.RoundCap.cap_metric
#print axioms RicciFlow.Poincare.RoundCap.cap_density
#print axioms RicciFlow.Poincare.RoundCap.cap_area
#print axioms RicciFlow.Poincare.RoundCap.rim_height
#print axioms RicciFlow.Poincare.RoundCap.filling_area
#print axioms RicciFlow.Poincare.RoundCap.leastArea_at_latitude
