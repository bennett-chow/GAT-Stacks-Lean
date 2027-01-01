/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import TranslatedWeak
import UpperEnergy

/-! # The upper estimate from the potential trace

The uniform bound for the speed is needed only on the translated test
support. Its terminal bound can be much smaller. Use the latter for the
limiting length and the former only to justify integration.
-/

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace MMPCheck.Projective

variable {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
  {σ : Measure S} [IsProbabilityMeasure σ]

private lemma translated_energy_bounds {ν : Measure E} [IsProbabilityMeasure ν]
    {K : Set E} (hk : ∀ᵐ w ∂ν, w ∈ K)
    {u : S → E → ℝ} (hm : AEStronglyMeasurable (uncurry u) (σ.prod ν))
    {L : ℝ} (hb : ∀ᵐ s ∂σ, ∀ w ∈ K, u s w ^ 2 ≤ L ^ 2) :
    Integrable (uncurry u) (σ.prod ν) ∧
      Integrable (fun p : S × E => u p.1 p.2 ^ 2) (σ.prod ν) ∧
      ∀ᵐ s ∂σ, ‖∫ w, u s w ^ 2 ∂ν‖ ≤ L ^ 2 := by
  have bound : ∀ᵐ p ∂σ.prod ν, u p.1 p.2 ^ 2 ≤ L ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hk] with p hs hw using hs _ hw
  refine ⟨(integrable_const |L|).mono' hm ?_,
    (integrable_const (L ^ 2)).mono' (hm.aemeasurable.pow_const 2).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [bound] with p hp
    change ‖u p.1 p.2‖ ≤ |L|
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mp hp
  · filter_upwards [bound] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp
  · filter_upwards [hb] with s hs
    have h : ∀ᵐ w ∂ν, ‖u s w ^ 2‖ ≤ L ^ 2 := by
      filter_upwards [hk] with w hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs w hw
    simpa only [integral_const, probReal_univ, one_smul] using
      norm_integral_le_of_norm_le (integrable_const (L ^ 2)) h

/-- Apply the segment estimate with no distributional convergence,
integrability, or averaged energy bounds supplied separately. The error
A pays for the two connectors. B bounds the terminal speed. -/
theorem translated_energy [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (J : E → E) (v : E) {O : Set E} (ho : IsOpen O) (hcv : Convex ℝ O) (h0 : (0 : E) ∈ O)
    {β χ φ : E → ℝ} (hβ : ContinuousOn β O) (hχ : ContinuousOn χ O)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hp : ∀ w, 0 ≤ φ w)
    (hi : (∫ w, φ w ∂μ) = 1)
    {F : ℝ → E → ℝ} (hf : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ContDiffOn ℝ ∞ (F t) O)
    (htr : ∀ K, IsCompact K → K ⊆ O → TendstoUniformlyOn F (F 0) (𝓝[>] 0) K)
    (x : S → E) (speed : ℝ → S → E → ℝ)
    (hs : ∀ᵐ s ∂σ, ∀ w ∈ tsupport φ, x s + w ∈ O)
    (heq : ∀ᵐ s ∂σ, ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ w ∈ tsupport φ,
      let y := x s + w
      speed t s w ^ 2 = β y + t * χ y +
        (fderiv ℝ (fderiv ℝ (F t)) y v v + fderiv ℝ (fderiv ℝ (F t)) y (J v) (J v)) / 2)
    (hm : ∀ᶠ t in 𝓝[≥] (0 : ℝ), AEStronglyMeasurable (uncurry (speed t))
      (σ.prod (μ.withDensity (fun w => ENNReal.ofReal (φ w)))))
    {d : ℝ → ℝ} {A B L : ℝ} (hb : 0 ≤ B)
    (terminal : ∀ᵐ s ∂σ, ∀ w ∈ tsupport φ, speed 0 s w ^ 2 ≤ B ^ 2)
    (cap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂σ, ∀ w ∈ tsupport φ, speed t s w ^ 2 ≤ L ^ 2)
    (paths : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ tsupport φ, d t ≤ A + ∫ s, speed t s w ∂σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), d t ≤ A + (B + ε) := by
  let ν := μ.withDensity (fun w => ENNReal.ofReal (φ w))
  obtain ⟨prob, inside⟩ := translated_measure hφ.continuous hk hp hi
  let : IsProbabilityMeasure ν := prob
  have ht := translated_energy_bounds inside (hm.self_of_nhdsWithin (mem_Ici.mpr le_rfl)) terminal
  have hpos := hm.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have weak := translated_weak μ J v ho hcv h0 hβ hχ hφ hk hp hf htr x speed hs heq
  refine upper_translated_segment (σ := σ) (ν := ν) (v := speed) (L := L ^ 2)
    hb ht.2.1.integral_prod_left ?_ ?_ ?_ ?_ weak
  · exact ht.2.2.mono fun _ h => (le_abs_self _).trans h
  · exact paths.mono fun _ h => inside.mono fun w hw => h w hw
  · filter_upwards [hpos, cap] with t hmt hct
    obtain ⟨i, j, _⟩ := translated_energy_bounds inside hmt hct
    exact ⟨i, j⟩
  · filter_upwards [hpos, cap] with t hmt hct using (translated_energy_bounds inside hmt hct).2.2

end MMPCheck.Projective
