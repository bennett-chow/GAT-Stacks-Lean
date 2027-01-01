/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.DividedSolution
import RicciFlow.Geometry.Metric.RicciSoliton.RadialFuchsian

/-! # Original profiles from actual divided solutions

The potential is the literal anchored interval integral. Its local smoothness
and derivative come from the zero-exponent Euler primitive, whose equality with
that integral is proved at every real endpoint, including zero.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantProfile
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

/-- Original radial profile in squared-radius coordinates. -/
def radialProfile (u : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : ℝ := 1 + s * (u s).1

/-- Original potential, anchored by its prescribed value at zero. -/
def potentialProfile (u : ℝ → ℝ × ℝ × ℝ) (b : ℝ) (s : ℝ) : ℝ :=
  b + ∫ t in (0 : ℝ)..s, (u t).2.2 / (2 * radialProfile u t)

/-- Actual derivatives recover the three original Fuchsian equations from
the cleared divided-variable source equation. The identities include zero. -/
theorem fuchsian_equations_of_divided {u : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hA : radialProfile u s ≠ 0)
    (heq : s • deriv u s = linearPart (u s) + s • nonlinear s (u s)) :
    2 * s * deriv (radialProfile u) s = (1 + s * (u s).2.1) - radialProfile u s ∧
      2 * s * deriv (fun t => 1 + t * (u t).2.1) s =
        (1 - (1 + s * (u s).2.1) ^ 2 + (1 + s * (u s).2.1) * (s * (u s).2.2)) /
          radialProfile u s ∧
      2 * s * deriv (fun t => t * (u t).2.2) s =
        (2 - 2 * (1 + s * (u s).2.1) ^ 2 + 3 * (1 + s * (u s).2.1) *
          (s * (u s).2.2)) / radialProfile u s := by
  have ha := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt
  have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt
  have hz := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hu.hasDerivAt
  change HasDerivAt (fun t => (u t).1) (deriv u s).1 s at ha
  change HasDerivAt (fun t => (u t).2.1) (deriv u s).2.1 s at hc
  change HasDerivAt (fun t => (u t).2.2) (deriv u s).2.2 s at hz
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) heq
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) heq
  simp only [linearPart, nonlinear, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, mul_zero, add_zero] at h1 h2 h3
  have hda : deriv (radialProfile u) s = (u s).1 + s * (deriv u s).1 := by
    change deriv (fun t => 1 + t * (u t).1) s = _
    simpa only [Pi.mul_apply, id_eq, one_mul] using ((hasDerivAt_id s).mul ha).const_add 1 |>.deriv
  have hdc : deriv (fun t => 1 + t * (u t).2.1) s = (u s).2.1 + s * (deriv u s).2.1 := by
    simpa only [Pi.mul_apply, id_eq, one_mul] using
      ((hasDerivAt_id s).mul hc).const_add 1 |>.deriv
  have hdz : deriv (fun t => t * (u t).2.2) s = (u s).2.2 + s * (deriv u s).2.2 := by
    simpa only [Pi.mul_def, id_eq, one_mul] using (hasDerivAt_id s |>.mul hz).deriv
  rw [hda, hdc, hdz]
  dsimp only [radialProfile] at hA ⊢
  constructor
  · rw [h1]; ring
  · constructor
    · field_simp [hA] at h2 ⊢
      nlinarith [congrArg (fun t : ℝ => s * t) h2]
    · field_simp [hA] at h3 ⊢
      nlinarith [congrArg (fun t : ℝ => s * t) h3]

/-- The reconstructed original profiles are smooth on the same interval,
with genuine origin derivatives, exact slope/momentum and original residuals. -/
theorem reconstruct_profiles {u : ℝ → ℝ × ℝ × ℝ} {d k : ℝ} (hd : 0 < d)
    (hu : ContDiffOn ℝ ∞ u (Ioo (-d) d)) (hu0 : u 0 = initial k)
    (hpos : ∀ s ∈ Ioo (-d) d, radialProfile u s ≠ 0)
    (heq : ∀ s ∈ Ioo (-d) d,
      s • deriv u s = linearPart (u s) + s • nonlinear s (u s)) (b : ℝ) :
    ContDiffOn ℝ ∞ (radialProfile u) (Ioo (-d) d) ∧
      ContDiffOn ℝ ∞ (potentialProfile u b) (Ioo (-d) d) ∧
      radialProfile u 0 = 1 ∧ potentialProfile u b 0 = b ∧
      HasDerivAt (radialProfile u) k 0 ∧ HasDerivAt (potentialProfile u b) (6 * k) 0 ∧
      (∀ s ∈ Ioo (-d) d,
        1 + s * (u s).2.1 = radialProfileSlope (radialProfile u) s ∧
        s * (u s).2.2 = radialSolitonMomentum (radialProfile u) (potentialProfile u b) s) ∧
      (∀ s ∈ Ioo (-d) d,
        radialSteadyRadialResidual (radialProfile u) (potentialProfile u b) s = 0 ∧
        radialSteadyTangentialResidual (radialProfile u) (potentialProfile u b) s = 0) := by
  let I := Ioo (-d) d
  let H : ℝ → ℝ := fun s => (u s).2.2 / (2 * radialProfile u s)
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hd, hd⟩
  have hA : ContDiffOn ℝ ∞ (radialProfile u) I :=
    contDiffOn_const.add (contDiffOn_id.mul hu.fst)
  have hH : ContDiffOn ℝ ∞ H I :=
    hu.snd.snd.div (contDiffOn_const.mul hA) (fun s hs => mul_ne_zero (by norm_num) (hpos s hs))
  have hint (s : ℝ) : EulerIntegral.primitive 0 H s = ∫ t in (0 : ℝ)..s, H t := by
    simpa only [Real.rpow_zero, one_smul] using EulerIntegral.abs_rpow_smul_primitive 0 H s
  have hBformula : potentialProfile u b = fun s => b + EulerIntegral.primitive 0 H s := by
    funext s
    simp only [hint, potentialProfile, H]
  have hB : ContDiffOn ℝ ∞ (potentialProfile u b) I := by
    rw [hBformula]
    exact contDiffOn_const.add (EulerIntegral.contDiffOn_primitive_Ioo (by norm_num)
      (neg_lt_zero.mpr hd) hd hH)
  have hBder (s : ℝ) (hs : s ∈ I) : HasDerivAt (potentialProfile u b) (H s) s := by
    rw [hBformula]
    simpa only [zero_smul, sub_zero] using (EulerIntegral.hasDerivAt_primitive_Ioo
      (by norm_num : (0 : ℝ) ≤ 0) (neg_lt_zero.mpr hd) hd hH.continuousOn hs).const_add b
  have hA0 : radialProfile u 0 = 1 := by simp [radialProfile]
  have hAd : HasDerivAt (radialProfile u) k 0 := by
    have huf := ((hu.fst.contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)).hasDerivAt
    change HasDerivAt (fun s => 1 + s * (u s).1) k 0
    simpa only [Pi.mul_apply, id_eq, hu0, initial, one_mul, zero_mul, add_zero]
      using ((hasDerivAt_id 0).mul huf).const_add 1
  have hBd : HasDerivAt (potentialProfile u b) (6 * k) 0 := by
    convert hBder 0 h0 using 1
    simp only [H, hu0, initial, hA0]
    ring
  have hsrc (s : ℝ) (hs : s ∈ I) :=
    fuchsian_equations_of_divided ((hu.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
      (by simp)) (hpos s hs) (heq s hs)
  have hC (s : ℝ) (hs : s ∈ I) :
      1 + s * (u s).2.1 = radialProfileSlope (radialProfile u) s := by
    have hh := (hsrc s hs).1
    dsimp only [radialProfileSlope]
    linarith
  have hz (s : ℝ) (hs : s ∈ I) :
      s * (u s).2.2 = radialSolitonMomentum (radialProfile u) (potentialProfile u b) s := by
    rw [radialSolitonMomentum, (hBder s hs).deriv]
    dsimp only [H]
    field_simp [hpos s hs]
  refine ⟨hA, hB, hA0, by simp [potentialProfile], hAd, hBd,
    fun s hs => ⟨hC s hs, hz s hs⟩, ?_⟩
  intro s hs
  by_cases hs0 : s = 0
  · subst s
    simp [radialSteadyRadialResidual, radialSteadyTangentialResidual, hA0, hAd.deriv, hBd.deriv]
  · have hCg : (fun t => 1 + t * (u t).2.1) =ᶠ[𝓝 s] radialProfileSlope (radialProfile u) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hC t ht
    have hzg : (fun t => t * (u t).2.2) =ᶠ[𝓝 s]
        radialSolitonMomentum (radialProfile u) (potentialProfile u b) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact hz t ht
    apply (radialSteadyResiduals_eq_zero_iff_fuchsian
      ((hA.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp))
      ((hB.contDiffAt (isOpen_Ioo.mem_nhds hs)).of_le (by simp)) hs0 (hpos s hs)).mpr
    simpa only [hCg.deriv_eq, hzg.deriv_eq, hC s hs, hz s hs] using hsrc s hs

/-- Original local steady profiles exist for every prescribed first radial
jet and potential value. The interval and functions are constructed outputs. -/
theorem exists_local_profiles (k b : ℝ) :
    ∃ (d : ℝ) (_ : 0 < d) (A B : ℝ → ℝ),
      ContDiffOn ℝ ∞ A (Ioo (-d) d) ∧ ContDiffOn ℝ ∞ B (Ioo (-d) d) ∧
      A 0 = 1 ∧ B 0 = b ∧ HasDerivAt A k 0 ∧ HasDerivAt B (6 * k) 0 ∧
      (∀ s ∈ Icc (-d) d, 1 / 2 ≤ A s) ∧
      (∀ s ∈ Ioo (-d) d,
        radialSteadyRadialResidual A B s = 0 ∧ radialSteadyTangentialResidual A B s = 0) := by
  obtain ⟨d, hd, u, _, hu, hu0, hbound, heq, _⟩ := exists_smooth_divided_solution k
  have hpos (s : ℝ) (hs : s ∈ Ioo (-d) d) : radialProfile u s ≠ 0 := by
    have hh := hbound s ⟨hs.1.le, hs.2.le⟩
    change 1 + s * (u s).1 ≠ 0
    linarith
  obtain ⟨hA, hB, hA0, hB0, hAd, hBd, _, hres⟩ := reconstruct_profiles hd hu hu0 hpos heq b
  exact ⟨d, hd, radialProfile u, potentialProfile u b, hA, hB, hA0, hB0, hAd, hBd, hbound, hres⟩

end BryantProfile
