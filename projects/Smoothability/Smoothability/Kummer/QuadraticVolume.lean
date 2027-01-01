/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionVolume

/-! # The actual quadratic lift preserves the normalized resolution volume form -/

public section
noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)
open ComplexTwoForm

@[expose] def quadraticChartLeft (z : ℂ × ℂ) : ℂ × ℂ := (z.1 ^ 2, z.2 / z.1)
@[expose] def quadraticChartRight (z : ℂ × ℂ) : ℂ × ℂ := (z.2 ^ 2, z.1 / z.2)

@[expose] def quadraticChartLeftDerivative (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  ((2 * z.1) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (z.1⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ -
      (z.2 / z.1 ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ)

@[expose] def quadraticChartRightDerivative (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  ((2 * z.2) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (z.2⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ -
      (z.1 / z.2 ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem hasFDerivAt_quadraticChartLeft (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
    HasFDerivAt quadraticChartLeft (quadraticChartLeftDerivative z) z := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
  have h₂ := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  convert (h₁.pow 2).prodMk (h₂.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z h₁)) using 1
  · funext w; simp [quadraticChartLeft, div_eq_mul_inv]
  · ext <;> simp [quadraticChartLeftDerivative, div_eq_mul_inv]

theorem hasFDerivAt_quadraticChartRight (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    HasFDerivAt quadraticChartRight (quadraticChartRightDerivative z) z := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
  have h₂ := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  convert (h₂.pow 2).prodMk (h₁.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z h₂)) using 1
  · funext w; simp [quadraticChartRight, div_eq_mul_inv]
  · ext <;> simp [quadraticChartRightDerivative, div_eq_mul_inv]

theorem quadraticChartLeft_volume (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
    pullback quadraticChartLeft (resolutionVolumeLocal false) z = const complexAreaForm z := by
  ext v
  rw [resolutionVolumeLocal, pullback_const_apply, (hasFDerivAt_quadraticChartLeft z hz).fderiv]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let w := fun i => NormedSpace.fromTangentSpace z (v i)
  change (1 / 2 : ℂ) *
    ((2 * z.1 * (w 0).1) * (z.1⁻¹ * (w 1).2 - z.2 / z.1 ^ 2 * (w 1).1) -
      (z.1⁻¹ * (w 0).2 - z.2 / z.1 ^ 2 * (w 0).1) * (2 * z.1 * (w 1).1)) =
    (w 0).1 * (w 1).2 - (w 0).2 * (w 1).1
  field_simp
  ring

theorem quadraticChartRight_volume (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    pullback quadraticChartRight (resolutionVolumeLocal true) z = const complexAreaForm z := by
  ext v
  rw [resolutionVolumeLocal, pullback_const_apply, (hasFDerivAt_quadraticChartRight z hz).fderiv]
  simp only [↓reduceIte]
  let w := fun i => NormedSpace.fromTangentSpace z (v i)
  change (-1 / 2 : ℂ) *
    ((2 * z.2 * (w 0).2) * (z.2⁻¹ * (w 1).1 - z.1 / z.2 ^ 2 * (w 1).2) -
      (z.2⁻¹ * (w 0).1 - z.1 / z.2 ^ 2 * (w 0).2) * (2 * z.2 * (w 1).2)) =
    (w 0).1 * (w 1).2 - (w 0).2 * (w 1).1
  field_simp
  ring

/-- A local lift through the actual quadratic blowdown computes the resolution form. -/
theorem resolutionVolume_of_quadraticLift
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
    {f : M → Resolution} {g : M → ℂ × ℂ} {x : M}
    (hg : ContMDiffAt I I ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, quadraticMap (g y) = resolutionMap (f y))
    (hx : resolutionMap (f x) ≠ coneVertex) :
    pullback f resolutionVolumeForm x = pullback g (const complexAreaForm) x := by
  have hq : quadraticMap (g x) ≠ coneVertex := he.self_of_nhds ▸ hx
  rcases cone_nonzero_coordinate (quadraticMap (g x)) hq with ha | hb
  · have ha' : (g x).1 ≠ 0 := by
      intro hz
      apply ha
      change (g x).1 ^ 2 = 0
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    have hne : ∀ᶠ y in 𝓝 x, (g y).1 ≠ 0 :=
      hg.continuousAt.fst (isOpen_ne.mem_nhds ha')
    have hr : MDifferentiableAt I I quadraticChartLeft (g x) :=
      (hasFDerivAt_quadraticChartLeft (g x) ha').differentiableAt.mdifferentiableAt
    have hm : resolutionVolumeParam false ∘ (quadraticChartLeft ∘ g) =ᶠ[𝓝 x] f := by
      filter_upwards [he, hne] with y hy hya
      apply resolutionMap_injective_away_vertex
        (x := OpenGluing.left resolutionTransition (quadraticChartLeft (g y)))
      · rw [ne_eq, resolutionMap_left, resolutionMapLeft_eq_vertex_iff]
        exact pow_ne_zero 2 hya
      · exact ((resolutionMap_left _).trans (quadratic_rational_left (g y) hya)).trans hy
    rw [← pullback_congr_at hm resolutionVolumeForm,
      pullback_comp_at _ _ (hr.comp x (hg.mdifferentiableAt (by simp)))
        (resolutionVolumeParam_localDiffeomorph false |>.contMDiff.mdifferentiableAt (by simp)),
      resolutionVolumeForm_pullback,
      pullback_comp_at _ _ (hg.mdifferentiableAt (by simp)) hr]
    exact pullback_congr_value (quadraticChartLeft_volume (g x) ha')
  · have hb' : (g x).2 ≠ 0 := by
      intro hz
      apply hb
      change (g x).2 ^ 2 = 0
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    have hne : ∀ᶠ y in 𝓝 x, (g y).2 ≠ 0 :=
      hg.continuousAt.snd (isOpen_ne.mem_nhds hb')
    have hr : MDifferentiableAt I I quadraticChartRight (g x) :=
      (hasFDerivAt_quadraticChartRight (g x) hb').differentiableAt.mdifferentiableAt
    have hm : resolutionVolumeParam true ∘ (quadraticChartRight ∘ g) =ᶠ[𝓝 x] f := by
      filter_upwards [he, hne] with y hy hyb
      apply resolutionMap_injective_away_vertex
        (x := OpenGluing.right resolutionTransition (quadraticChartRight (g y)))
      · rw [ne_eq, resolutionMap_right, resolutionMapRight_eq_vertex_iff]
        exact pow_ne_zero 2 hyb
      · exact ((resolutionMap_right _).trans (quadratic_rational_right (g y) hyb)).trans hy
    rw [← pullback_congr_at hm resolutionVolumeForm,
      pullback_comp_at _ _ (hr.comp x (hg.mdifferentiableAt (by simp)))
        (resolutionVolumeParam_localDiffeomorph true |>.contMDiff.mdifferentiableAt (by simp)),
      resolutionVolumeForm_pullback,
      pullback_comp_at _ _ (hg.mdifferentiableAt (by simp)) hr]
    exact pullback_congr_value (quadraticChartRight_volume (g x) hb')

end Smoothability.Kummer
