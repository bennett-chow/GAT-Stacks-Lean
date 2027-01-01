/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import TranslatedPairing
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weak convergence of the averaged squared speed

The translation measure has a smooth compactly supported density with
respect to the same Haar measure as the spatial test. A segment parameter
is fixed before taking the time limit. Its center need not be measurable
for this step.
-/

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace MMPCheck.Projective

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The translation probability is carried by the actual test support. -/
theorem translated_measure {φ : E → ℝ} (hφ : Continuous φ)
    (hk : HasCompactSupport φ) (hp : ∀ w, 0 ≤ φ w) (hi : (∫ w, φ w ∂μ) = 1) :
    let ν := μ.withDensity (fun w => ENNReal.ofReal (φ w))
    IsProbabilityMeasure ν ∧ ∀ᵐ w ∂ν, w ∈ tsupport φ := by
  refine ⟨⟨?_⟩, ?_⟩
  · have h := hφ.integrable_of_hasCompactSupport (μ := μ) hk
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hp), hi, ENNReal.ofReal_one]
  · apply (ae_withDensity_iff hφ.measurable.ennreal_ofReal).mpr
    filter_upwards with w hw
    exact subset_tsupport φ fun h => hw (by rw [h, ENNReal.ofReal_zero])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma translated_integral {φ : E → ℝ} (hφ : Continuous φ) (hp : ∀ w, 0 ≤ φ w)
    (x : E) (f : E → ℝ) :
    (∫ w, f w ∂μ.withDensity (fun w => ENNReal.ofReal (φ w))) =
      ∫ y, φ (y - x) * f (y - x) ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hφ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_add_right_eq_self (fun y => φ (y - x) * f (y - x)) x]
  simp only [add_sub_cancel_right, smul_eq_mul, ENNReal.toReal_ofReal (hp _)]

/-- The weak hypothesis of the translated-segment comparison. The values
of the integrand outside the translation support are immaterial. Time zero
denotes the smooth terminal metric in the same coordinates. -/
theorem translated_weak [MeasurableSpace S] {σ : Measure S}
    (μ : Measure E) [μ.IsAddHaarMeasure] (J : E → E) (v : E)
    {O : Set E} (ho : IsOpen O) (hcv : Convex ℝ O) (h0 : (0 : E) ∈ O)
    {β χ φ : E → ℝ} (hβ : ContinuousOn β O) (hχ : ContinuousOn χ O)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hp : ∀ w, 0 ≤ φ w)
    {F : ℝ → E → ℝ} (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ContDiffOn ℝ ∞ (F t) O)
    (htr : ∀ K, IsCompact K → K ⊆ O → TendstoUniformlyOn F (F 0) (𝓝[>] 0) K)
    (x : S → E) (speed : ℝ → S → E → ℝ)
    (hs : ∀ᵐ s ∂σ, ∀ w ∈ tsupport φ, x s + w ∈ O)
    (heq : ∀ᵐ s ∂σ, ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ w ∈ tsupport φ,
      let y := x s + w
      speed t s w ^ 2 = β y + t * χ y +
        (fderiv ℝ (fderiv ℝ (F t)) y v v + fderiv ℝ (fderiv ℝ (F t)) y (J v) (J v)) / 2) :
    let ν := μ.withDensity (fun w => ENNReal.ofReal (φ w))
    ∀ᵐ s ∂σ, Tendsto (fun t => ∫ w, speed t s w ^ 2 ∂ν) (𝓝[>] 0)
      (𝓝 (∫ w, speed 0 s w ^ 2 ∂ν)) := by
  filter_upwards [hs, heq] with s hst he
  let ψ := fun y => φ (y - x s)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hc : HasCompactSupport ψ := hk.comp_homeomorph (Homeomorph.subRight (x s))
  have hm (y : E) (hy : y ∈ tsupport ψ) : y - x s ∈ tsupport φ :=
    tsupport_comp_subset_preimage φ (continuous_id.sub continuous_const) hy
  have hsub : tsupport ψ ⊆ O := by
    intro y hy
    have h := hst _ (hm y hy)
    rwa [add_comm, sub_add_cancel] at h
  let g := fun t y => speed t s (y - x s) ^ 2
  have hid (t : ℝ) :
      (∫ w, speed t s w ^ 2 ∂μ.withDensity (fun w => ENNReal.ofReal (φ w))) =
        ∫ y, ψ y * g t y ∂μ :=
    translated_integral hφ.continuous hp (x s) (fun w => speed t s w ^ 2)
  simp_rw [hid]
  apply translated_pairing J v ho hcv h0 hβ hχ hψ hc hsub hf (htr _ hc hsub)
  filter_upwards [he] with t ht
  intro y hy
  have h := ht _ (hm y hy)
  dsimp only at h
  rw [add_comm (x s), sub_add_cancel] at h
  exact h

end MMPCheck.Projective
