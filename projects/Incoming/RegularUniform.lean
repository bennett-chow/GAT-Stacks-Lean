/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted proof of the uniform initial trace on the common regular open.
-/
import ResolutionChord
import ResolutionUpper

/-! # Uniform convergence on the common regular open

The inclusion q of the open into a compact resolution supplies the
centers for a finite cover. The prescribed value U lives on the
resolution. The functions at positive times and the measure used for
their averages live on the open. We use the same normalization for
the trace in measure, the corrected concavity and the averages.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MMPCheck

variable {S : Type*} {T d : ℝ} {F : ℝ → S → ℝ}

/-- Bounds at two fixed proper times control all early upper values. -/
theorem regular_ceiling {b K : ℝ} (hb : 0 < b) (hbT : 2 * b < T)
    (h₁ : ∀ x, |F b x| ≤ K) (h₂ : ∀ x, |F (2 * b) x| ≤ K)
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, F t x ≤ C := by
  let k := (-K - d * (2 * b) * Real.log (2 * b) - (K - d * b * Real.log b)) / b
  refine ⟨K - scalarShift d k b + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb,
    (scalarShift_tendsto d k).eventually (gt_mem_nhds zero_lt_one)] with t ht hsmall
  intro x
  have hm : MonotoneOn (fun s => F s x - scalarShift d k s) (Ioc 0 b) :=
    scalar_monotone_of_concavity (φ := fun s => F s x) hb hbT (hc x) (h₁ x) (h₂ x)
  have h := hm ⟨ht.1, ht.2.le⟩ ⟨hb, le_rfl⟩ ht.2.le
  change scalarShift d k t < 1 at hsmall
  linarith only [h, (abs_le.mp (h₁ x)).2, hsmall]

variable [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] {U : M → ℝ}

/-- The prescribed continuous initial potential controls every regular
center with a common error tending to zero. The positive slices need
only be continuous on S and bounded on each proper time slab. -/
theorem regular_uniform (hT : 0 < T) (q : S → M) (hq : Continuous q)
    (hU : Continuous U) (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (slab : ∀ a c : ℝ, 0 < a → a ≤ c → c < T →
      ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |F s x| ≤ L)
    (hc : ∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (trace : TendstoInMeasure μ F (𝓝[>] 0) (U ∘ q))
    (means : HasCorrectedMeans (𝓝[>] 0) q μ (fun t _ => F t)) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - U (q x)| ≤ ε t := by
  let b := T / 3
  have hb : 0 < b := by unfold b; linarith
  have hbT : 2 * b < T := by unfold b; linarith
  have hle : b ≤ 2 * b := by linarith
  obtain ⟨K, hK⟩ := slab b (2 * b) hb hle hbT
  have h₁ := hK b ⟨le_rfl, hle⟩
  have h₂ := hK (2 * b) ⟨hle, le_rfl⟩
  obtain ⟨C, bound⟩ := regular_ceiling hb hbT h₁ h₂ hc
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  have hval (x : S) : |U (q x)| ≤ L := by
    simpa only [Real.norm_eq_abs] using hL (q x) (mem_univ _)
  have cU := hU.comp hq
  apply resolution_modulus (F := F) (U := U ∘ q)
  · have bd : ∀ᶠ t in 𝓝[>] (0 : ℝ), Measurable (F t) ∧
        ∀ x, F t x - (U ∘ q) x ≤ |C| + |L| + 1 := by
      filter_upwards [Ioo_mem_nhdsGT hT, bound] with t ht hbnd
      refine ⟨(hF t ht).measurable, fun x => ?_⟩
      simp only [Function.comp_apply]
      linarith only [(abs_le.mp (hval x)).1, hbnd x, le_abs_self C, le_abs_self L]
    intro ε hε
    have up := trace.upper_of_submeans (means.trace_means ⟨U, hU, rfl⟩) cU.measurable
      (by positivity : 0 < |C| + |L| + 1) bd hε
    filter_upwards [up] with t ht
    intro x
    linarith only [ht x]
  intro ε hε
  have hlim := scalarShift_tendsto (-(d * b)) (L + K + d * b * Real.log b)
  filter_upwards [Ioo_mem_nhdsGT hb, hlim.eventually (gt_mem_nhds (mul_pos hb hε))]
    with t ht herr
  intro x
  have hch := resolution_chord (Ω := (univ : Set S)) dense_univ cU hF
    (fun y _ => hc y) trace ht.1 ht.2 (hle.trans_lt hbT) x
  rw [Real.log_div ht.1.ne' hb.ne'] at hch
  have hx : (U ∘ q) x - F b x ≤ L + K := by
    simp only [Function.comp_apply]
    linarith only [(abs_le.mp (hval x)).2, (abs_le.mp (h₁ x)).1]
  have he : b * ((U ∘ q) x - F t x) ≤
      scalarShift (-(d * b)) (L + K + d * b * Real.log b) t := by
    unfold scalarShift
    linarith only [hch, mul_le_mul_of_nonneg_left hx ht.1.le]
  exact le_of_mul_le_mul_left (he.trans (le_of_lt herr)) hb

end MMPCheck
