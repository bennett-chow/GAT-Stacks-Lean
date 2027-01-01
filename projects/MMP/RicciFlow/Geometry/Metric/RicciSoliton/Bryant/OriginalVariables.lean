/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Forcing
import RicciFlow.Geometry.Metric.RicciSoliton.RadialFuchsian
import RicciFlow.Geometry.Metric.RicciSoliton.RadialLocalModel
import RicciFlow.Analysis.Calculus.DSlope.Germ

/-! # Genuine divided variables of original local steady profiles

Only positive-radius equations are used. At zero the divided differences carry
actual derivatives; the reverse substitution is proved using quotient rules.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- Original locally smooth profiles satisfy the forced origin compatibility;
only the positive residual equation is assumed. -/
theorem origin_compatibility_of_local_profiles {A B : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    deriv B 0 = 6 * deriv A 0 := by
  obtain ⟨r, hr, hrd, A₁, B₁, hA₁, hB₁, _, heA, heB⟩ :=
    exists_pos_contDiff_extensions hd hA hB (by rw [h0]; norm_num)
  have hAg {s : ℝ} (hs : s ∈ Ioo (-r) r) : A₁ =ᶠ[𝓝 s] A :=
    heA.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hBg {s : ℝ} (hs : s ∈ Ioo (-r) r) : B₁ =ᶠ[𝓝 s] B :=
    heB.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hc := radialSteadyRadialResidual_origin_compatibility_of_pos_lt
    (hA₁.of_le (by simp)) (hB₁.of_le (by simp)) ((heA hz).trans h0) hr
    (fun s hs hsr => by
      rw [(radialSteadyResiduals_congr_of_eventuallyEq
        (hAg ⟨by linarith, hsr⟩) (hBg ⟨by linarith, hsr⟩)).1]
      exact heq s ⟨hs, hsr.trans hrd⟩)
  simpa only [(hBg hz).deriv_eq, (hAg hz).deriv_eq] using hc

/-- The genuine quotient rule turns the original first-order equations into
the divided-variable derivative equation, in the reverse direction. -/
theorem hasDerivAt_divided_of_fuchsian {A C z : ℝ → ℝ} {s Ap Cp zp : ℝ}
    (hs : s ≠ 0) (hA : A s ≠ 0)
    (hAd : HasDerivAt A Ap s) (hCd : HasDerivAt C Cp s) (hzd : HasDerivAt z zp s)
    (h1 : 2 * s * Ap = C s - A s)
    (h2 : 2 * s * Cp = (1 - C s ^ 2 + C s * z s) / A s)
    (h3 : 2 * s * zp = (2 - 2 * C s ^ 2 + 3 * C s * z s) / A s) :
    let u := fun t => ((A t - 1) / t, (C t - 1) / t, z t / t)
    HasDerivAt u (s⁻¹ • linearPart (u s) + nonlinear s (u s)) s := by
  have ha := (hAd.sub_const 1).div (hasDerivAt_id s) hs
  have hc := (hCd.sub_const 1).div (hasDerivAt_id s) hs
  have hz := hzd.div (hasDerivAt_id s) hs
  have hAp : Ap = (C s - A s) / (2 * s) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hs)).mpr
    nlinarith [h1]
  have hCp : Cp = ((1 - C s ^ 2 + C s * z s) / A s) / (2 * s) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hs)).mpr
    nlinarith [h2]
  have hzp : zp = ((2 - 2 * C s ^ 2 + 3 * C s * z s) / A s) / (2 * s) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hs)).mpr
    nlinarith [h3]
  have hden : 1 + s * ((A s - 1) / s) = A s := by field_simp; ring
  have hval : ((Ap * s - (A s - 1)) / s ^ 2,
      (Cp * s - (C s - 1)) / s ^ 2, (zp * s - z s) / s ^ 2) =
      s⁻¹ • linearPart ((A s - 1) / s, (C s - 1) / s, z s / s) +
        nonlinear s ((A s - 1) / s, (C s - 1) / s, z s / s) := by
    rw [hAp, hCp, hzp]
    ext <;> dsimp [linearPart, nonlinear]
    all_goals try rw [hden]
    all_goals (field_simp [hs, hA]; ring)
  have hh := ha.prodMk (hc.prodMk hz)
  simpa only [Pi.div_apply, id_eq, mul_one, hval] using hh

/-- Canonically filled divided variables of the actual original profiles. -/
def dividedProfile (A B : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (dslope A 0 s, dslope (radialProfileSlope A) 0 s,
    dslope (radialSolitonMomentum A B) 0 s)

/-- Actual local regularity makes the filled triple continuous through the tip. -/
theorem continuousOn_dividedProfile {A B : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d)) :
    ContinuousOn (dividedProfile A B) (Ioo (-d) d) := by
  have hn : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hd) hd
  have hC : ContDiffOn ℝ ∞ (radialProfileSlope A) (Ioo (-d) d) := by
    exact hA.add ((contDiffOn_const.mul contDiffOn_id).mul
      (hA.deriv_of_isOpen isOpen_Ioo (by simp)))
  have hz : ContDiffOn ℝ ∞ (radialSolitonMomentum A B) (Ioo (-d) d) := by
    exact ((contDiffOn_const.mul contDiffOn_id).mul hA).mul
      (hB.deriv_of_isOpen isOpen_Ioo (by simp))
  have hc {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo (-d) d)) :
      ContinuousOn (dslope f 0) (Ioo (-d) d) :=
    (continuousOn_dslope hn).mpr ⟨hf.continuousOn,
      (hf.contDiffAt hn).differentiableAt (by simp)⟩
  exact (hc hA).prodMk ((hc hC).prodMk (hc hz))

/-- The origin value is forced by the genuine local equation, not by division. -/
theorem dividedProfile_zero {A B : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    dividedProfile A B 0 = initial (deriv A 0) := by
  have hn : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hd) hd
  have hA2 : ContDiffAt ℝ 2 A 0 := (hA.contDiffAt hn).of_le (by simp)
  have hB2 : ContDiffAt ℝ 2 B 0 := (hB.contDiffAt hn).of_le (by simp)
  have hC := hasDerivAt_radialProfileSlope_zero hA2
  have hz := hasDerivAt_radialSolitonMomentum (hA2.differentiableAt (by norm_num)) hB2
  have hc := origin_compatibility_of_local_profiles hd hA hB h0 heq
  ext <;> simp [dividedProfile, initial, dslope_same, hC.deriv, hz.deriv, h0, hc]
  ring

/-- The original radial profile is recovered even at zero by multiplication. -/
theorem radialProfile_eq_dividedProfile {A B : ℝ → ℝ} (h0 : A 0 = 1) (s : ℝ) :
    A s = 1 + s * (dividedProfile A B s).1 := by
  have h := sub_smul_dslope A 0 s
  simp only [sub_zero, smul_eq_mul, h0] at h
  change A s = 1 + s * dslope A 0 s
  linarith

/-- The original momentum is recovered by the same genuine filled identity. -/
theorem momentum_eq_dividedProfile (A B : ℝ → ℝ) (s : ℝ) :
    radialSolitonMomentum A B s = s * (dividedProfile A B s).2.2 := by
  have h := sub_smul_dslope (radialSolitonMomentum A B) 0 s
  simpa [dividedProfile, radialSolitonMomentum] using h.symm

/-- Away from zero the filled triple agrees on a genuine neighborhood with the
actual quotient triple, including its original normalization constants. -/
theorem dividedProfile_eventuallyEq_quotients {A B : ℝ → ℝ} {s : ℝ}
    (h0 : A 0 = 1) (hs : s ≠ 0) :
    dividedProfile A B =ᶠ[𝓝 s] fun t =>
      ((A t - 1) / t, (radialProfileSlope A t - 1) / t,
        radialSolitonMomentum A B t / t) := by
  filter_upwards [dslope_eventuallyEq_slope_of_ne A hs,
    dslope_eventuallyEq_slope_of_ne (radialProfileSlope A) hs,
    dslope_eventuallyEq_slope_of_ne (radialSolitonMomentum A B) hs] with t ha hc hz
  simp only [dividedProfile, ha, hc, hz, slope, sub_zero, vsub_eq_sub,
    smul_eq_mul, h0, radialProfileSlope, radialSolitonMomentum, mul_zero, zero_mul,
    add_zero, sub_zero]
  simp only [div_eq_mul_inv, mul_comm]

/-- Actual original residual equations imply the actual filled derivative equation
at each nonzero point with protected radial profile. -/
theorem hasDerivAt_dividedProfile {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (h0 : A 0 = 1) (hs : s ≠ 0) (hpos : A s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (dividedProfile A B)
      (s⁻¹ • linearPart (dividedProfile A B s) + nonlinear s (dividedProfile A B s)) s := by
  obtain ⟨h1, h2, h3⟩ :=
    (radialSteadyResiduals_eq_zero_iff_fuchsian hA hB hs hpos).mp heq
  have hAd := (hA.differentiableAt (by norm_num)).hasDerivAt
  have hCd := (hasDerivAt_radialProfileSlope hA).differentiableAt.hasDerivAt
  have hzd := (hasDerivAt_radialSolitonMomentum hAd.differentiableAt hB).differentiableAt.hasDerivAt
  have h := hasDerivAt_divided_of_fuchsian hs hpos hAd hCd hzd h1 h2 h3
  have hg := dividedProfile_eventuallyEq_quotients (B := B) h0 hs
  dsimp only at h
  rw [← hg.eq_of_nhds] at h
  exact h.congr_of_eventuallyEq hg

/-- Actual shifted variables of the original profile pair. -/
def shiftedProfile (k : ℝ) (A B : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  coordinates (dividedProfile A B s - initial k)

/-- The protected analytic denominator is precisely the original radial profile. -/
theorem denominator_shiftedProfile (k : ℝ) {A B : ℝ → ℝ} (h0 : A 0 = 1) (s : ℝ) :
    denominator k s (shiftedProfile k A B s) = A s := by
  rw [radialProfile_eq_dividedProfile (B := B) h0 s]
  simp [denominator, shiftedProfile, initial]

/-- Continuity of original locally smooth profiles transfers through the actual shift. -/
theorem continuousOn_shiftedProfile (k : ℝ) {A B : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d)) :
    ContinuousOn (shiftedProfile k A B) (Ioo (-d) d) :=
  coordinates.continuous.comp_continuousOn
    ((continuousOn_dividedProfile hd hA hB).sub continuousOn_const)

/-- Actual local compatibility supplies the zero initial shifted value. -/
theorem shiftedProfile_zero {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    shiftedProfile k A B 0 = 0 := by
  simp [shiftedProfile, dividedProfile_zero hd hA hB h0 heq, hk]

/-- The actual original positive equation becomes the actual shifted equation;
no integral identity or bound is assumed in this transport. -/
theorem hasDerivAt_shiftedProfile (k : ℝ) {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (h0 : A 0 = 1) (hs : s ≠ 0) (hpos : A s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (shiftedProfile k A B)
      (s⁻¹ • TriangularEuler.linearPart (shiftedProfile k A B s) +
        forcing k s (shiftedProfile k A B s)) s := by
  have h := hasDerivAt_coordinates_sub_initial k
    (u := dividedProfile A B) (F := fun t => nonlinear t (dividedProfile A B t)) (s := s)
    (hasDerivAt_dividedProfile hA hB h0 hs hpos heq)
  have hf : forcing k s (shiftedProfile k A B s) =
      coordinates (nonlinear s (dividedProfile A B s)) := by
    simp only [forcing, shiftedProfile, ContinuousLinearEquiv.symm_apply_apply]
    congr 2
    abel
  rw [hf]
  exact h

end BryantProfile
