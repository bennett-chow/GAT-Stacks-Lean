/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed trace on the resolution.
-/
import ResolutionChord
import ResolutionUpper

/-! # Uniform convergence on the whole compact resolution

Two fixed proper slices control a common early upper bound. The
prescribed trace fixes the additive constant. No time derivative at
the singular time and no uniform spatial modulus of the slices enter.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MMPCheck

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {Ω : Set M}
    {T d : ℝ} {F : ℝ → M → ℝ} {U : M → ℝ}

/-- The smallest corrected secant between b and 2b bounds the slope of
every earlier secant from below. Work first on the dense regular open. -/
theorem resolution_ceiling (hT : 0 < T) (hΩ : Dense Ω)
    (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, F t x ≤ C := by
  let b := T / 3
  have hb : 0 < b := by unfold b; linarith
  have hbT : 2 * b < T := by unfold b; linarith
  have hb' : b < T := by linarith
  let Q := fun t x => F t x - d * t * Real.log t
  have hq (t : ℝ) (ht : t ∈ Ioo 0 T) : Continuous (Q t) :=
    (hF t ht).sub continuous_const
  obtain ⟨k, hk⟩ := isCompact_univ.bddBelow_image
    (((hq (2 * b) ⟨by positivity, hbT⟩).sub (hq b ⟨hb, hb'⟩)).div_const b).continuousOn
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (hq b ⟨hb, hb'⟩).continuousOn
  refine ⟨C - k * b + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb,
    (scalarShift_tendsto d k).eventually (gt_mem_nhds zero_lt_one)] with t ht hsmall
  have bound (x : M) (hx : x ∈ Ω) : F t x ≤ C - k * b + 1 := by
    have hl : k ≤ (Q (2 * b) x - Q b x) / b := hk ⟨x, mem_univ _, rfl⟩
    have hu : Q b x ≤ C := hC ⟨x, mem_univ _, rfl⟩
    have h := scalar_secant_monotone hb hbT (hc x hx) hl
      ⟨ht.1, ht.2.le⟩ ⟨hb, le_rfl⟩ ht.2.le
    change scalarShift d k t < 1 at hsmall
    unfold scalarShift at hsmall
    unfold Q at hu
    linarith only [h, hu, hsmall]
  exact fun x => le_on_closure bound (hF _ ⟨ht.1, ht.2.trans hb'⟩).continuousOn
    continuousOn_const (hΩ x)

/-- Upgrade the normalized L¹ trace using the local corrected means and
the proper-time corrected concavity on a dense open. -/
theorem resolution_uniform [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hT : 0 < T) (hΩ : Dense Ω) (hU : Continuous U)
    (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (trace : Tendsto (fun t => eLpNorm (F t - U) 1 μ) (𝓝[>] 0) (𝓝 0))
    (means : HasCorrectedMeans (𝓝[>] 0) id μ (fun t _ => F t)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - U x| ≤ ε t := by
  obtain ⟨C, bound⟩ := resolution_ceiling hT hΩ hF hc
  have tr := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero trace
  exact resolution_modulus (resolution_upper hT hU hF bound tr means)
    (resolution_uniform_lower hT hΩ hU hF hc tr)

end MMPCheck
