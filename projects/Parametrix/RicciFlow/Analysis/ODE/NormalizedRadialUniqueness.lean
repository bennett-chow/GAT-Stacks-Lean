/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.RadialTransport
import RicciFlow.Analysis.ODE.EulerUniqueness

/-! # Uniqueness of actual normalized positive radial transport amplitudes -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
open DifferentialGeometry.Integral
namespace RadialTransport
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The genuine radial integral integrating factor is continuous on its full
star domain, including the origin. -/
theorem continuousOn_integratingFactor {U : Set F} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {B : F → ℝ} (hB : ContDiffOn ℝ 1 B U) :
    ContinuousOn (integratingFactor B) U := by
  have hC := continuousOn_radialIntegral 0 hstar
    (hB.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hD := continuousOn_radialIntegral 0 hstar hC
  exact Real.continuous_exp.comp_continuousOn (hD.clm_apply continuousOn_id).neg

/-- Actual continuous normalized radial solutions agree with the genuine
integrating factor, without any derivative assumption at the radial origin. -/
theorem eq_integratingFactor_of_radial_equation {U : Set F} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {B f : F → ℝ} (hB : ContDiffOn ℝ 1 B U)
    (hB0 : B 0 = 0) (hf : ContinuousOn f U) (hf0 : f 0 = 1)
    (hfd : ∀ v ∈ U, HasDerivAt (fun t : ℝ => f (t • v)) (-B v * f v) 1)
    {v : F} (hv : v ∈ U) : f v = integratingFactor B v := by
  let a := integratingFactor B
  have ha := continuousOn_integratingFactor hU hstar hB
  have hpath : MapsTo (fun s : ℝ => s • v) (Icc (0 : ℝ) 1) U :=
    fun _ hs => hstar.smul_mem hv hs.1 hs.2
  have hc : ContinuousOn (fun s : ℝ => s • v) (Icc (0 : ℝ) 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have hcurve (u : F → ℝ)
      (hu : ∀ w ∈ U, HasDerivAt (fun t : ℝ => u (t • w)) (-B w * u w) 1)
      (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => u (t • v)) (-B (s • v) * u (s • v) / s) s := by
    have hs0 := hs.1.ne'
    have hd : HasDerivAt (fun t : ℝ => u (t • (s • v)))
        (-B (s • v) * u (s • v)) (s / s) := by
      simpa only [div_self hs0] using hu (s • v) (hpath (Ioo_subset_Icc_self hs))
    have he := hd.comp s (h := fun t : ℝ => t / s) ((hasDerivAt_id s).div_const s)
    convert he using 1
    · funext t
      simp only [Function.comp_apply, smul_smul, div_mul_cancel₀ _ hs0]
    · simp only [mul_one_div]
  let z := fun s : ℝ => f (s • v) / a (s • v) - 1
  have hzc : ContinuousOn z (Icc 0 1) :=
    ((hf.comp hc hpath).div (ha.comp hc hpath)
      (fun s _ => (integratingFactor_pos B (s • v)).ne')).sub continuousOn_const
  have hzd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt z (-(0 : ℝ) / s * z s) s := by
    have had := hcurve a (fun w hw => hasDerivAt_integratingFactor_smul hU hstar hB hB0 hw) s hs
    have hd := ((hcurve f hfd s hs).div had (integratingFactor_pos B (s • v)).ne').sub_const 1
    apply hd.congr_deriv
    field_simp
    ring
  have hz := eq_zero_of_euler_equation 0 z hzc
    (by simpa only [Nat.cast_zero] using hzd) (fun _ => by
    simp only [z, zero_smul, hf0, a, integratingFactor_zero, div_one, sub_self])
  have he : f v / a v = 1 := sub_eq_zero.mp (by simpa only [z, one_smul] using hz)
  exact (div_eq_one_iff_eq (integratingFactor_pos B v).ne').mp he

end RadialTransport
