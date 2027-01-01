/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.TranslatedBilinearQuotient

/-! # Translated mass quotients for the actual measurable representatives -/
noncomputable section
open Set Filter
open scoped Topology
namespace MeasureTheory

/-- The two-sided translated quotient is unchanged by the actual MemLp representatives. -/
theorem localized_translated_bilinear_quotient_memLp
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J R : ℝ → X →L[ℝ] Y →L[ℝ] ℝ)
    (hJm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × Y) => J p.1 p.2.1 p.2.2))
    (hRm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × Y) => R p.1 p.2.1 p.2.2))
    {C L lo hi : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hRb : ∀ t x y, |R t x y| ≤ C * ‖x‖ * ‖y‖)
    (hJb : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, ∀ x y,
      |(J t - J s) x y| ≤ L * |t - s| * ‖x‖ * ‖y‖)
    (hFTC : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, ∀ x y,
      J b x y - J a x y = ∫ r in a..b, R r x y)
    (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo lo hi)
    (u : ℝ → X) (v : ℝ → Y) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((J (t + h) - J t) (u t) (v (t + h)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((J (t + h) - J t) (u t) (v (t + h)) / h - R t (u t) (v t))‖)
      (𝓝[≠] 0) (𝓝 0) := by
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : U =ᵐ[volume] u := MemLp.coeFn_toLp _
  have hV : V =ᵐ[volume] v := MemLp.coeFn_toLp _
  have hshift (h : ℝ) : (fun t => V (t+h)) =ᵐ[volume] (fun t => v (t+h)) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hV
  obtain ⟨hi, ht⟩ := localized_translated_bilinear_quotient J R hJm hRm hC hL
    hRb hJb hFTC η hη hηc hηs U V
  refine ⟨?_, ?_⟩
  · filter_upwards [hi] with h hh
    apply hh.congr
    filter_upwards [hU, hshift h] with t hUt hVt
    rw [hUt, hVt]
  · apply ht.congr'
    filter_upwards with h
    apply integral_congr_ae
    filter_upwards [hU, hV, hshift h] with t hUt hVt hVth
    rw [hUt, hVt, hVth]

end MeasureTheory
