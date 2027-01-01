/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakDualSecantIdentity

/-! # Weak excess identity for actual measurable tests -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private lemma cutoff_integral {T : ℝ} {η : ℝ → ℝ}
    (hηs : tsupport η ⊆ Icc (0 : ℝ) T) (f : ℝ → ℝ) :
    (∫ t, η t * f t ∂timeMeasure T) = ∫ t, η t * f t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hηs h)), zero_mul]

/-- The weak identity holds for the actual admitted test, independent of chosen representatives. -/
theorem timeH1.chain_identity_of_raw_secant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (hT : 0 < T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (W : ℝ → X) (hW : MemLp W 2 volume)
    (e : ℝ → ℝ) (he : Integrable e volume)
    (hcross : (fun t => p.toFun t (W t)) =ᵐ[timeMeasure T] e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηn : ∀ t, 0 ≤ η t)
    (C : ℝ → ℝ → ℝ) (ell : ℝ)
    (hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) volume)
    (hClim : Tendsto (fun h : ℝ => ∫ t, η t * C h t) (𝓝[≠] 0) (𝓝 ell))
    (hsec : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * p.toFun t ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t) :
    Integrable (fun t => _root_.deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * p.deriv t (W t)) (timeMeasure T) ∧
    (∫ t, _root_.deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * p.deriv t (W t) ∂timeMeasure T) + ell = 0 := by
  let V : timeL2 X T := (hW.restrict (Icc (0 : ℝ) T)).toLp W
  have hV : V =ᵐ[timeMeasure T] W := MemLp.coeFn_toLp _
  have hz : (Icc (0 : ℝ) T).indicator V =ᵐ[volume] (Icc (0 : ℝ) T).indicator W :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hV
  have hshift (h : ℝ) :
      (fun t => (Icc (0 : ℝ) T).indicator V (t + h)) =ᵐ[volume]
        fun t => (Icc (0 : ℝ) T).indicator W (t + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hz
  have hcrossV : (fun t => p.toFun t (V t)) =ᵐ[timeMeasure T] e := by
    filter_upwards [hV, hcross] with t hv hc
    rw [hv, hc]
  have hCi' : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * C h t) (timeMeasure T) :=
    hCi.mono (fun _ hh => hh.restrict)
  have hcut (h : ℝ) : (∫ t, η t * C h t ∂timeMeasure T) = ∫ t, η t * C h t :=
    cutoff_integral (hηs.trans Ioo_subset_Icc_self) _
  have hClim' : Tendsto (fun h : ℝ => ∫ t, η t * C h t ∂timeMeasure T)
      (𝓝[≠] 0) (𝓝 ell) := by
    simpa only [hcut] using hClim
  have hsecV : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂timeMeasure T, t ∈ tsupport η →
      2 * p.toFun t ((Icc (0 : ℝ) T).indicator V (t + h) -
        (Icc (0 : ℝ) T).indicator V t) ≤ e (t + h) - e t + h * C h t := by
    filter_upwards [hsec] with h hs
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_of_ae hz,
      ae_restrict_of_ae (hshift h)] with t ht hz₀ hz₁
    rw [hz₀, hz₁]
    exact ht
  obtain ⟨hEi, hBi, hid⟩ := p.chain_identity_of_secant hT V e he hcrossV η hη hηc hηs hηn
    C ell hCi' hClim' hsecV
  have hb : (fun t => η t * p.deriv t (V t)) =ᵐ[timeMeasure T]
      fun t => η t * p.deriv t (W t) := by
    filter_upwards [hV] with t ht
    rw [ht]
  refine ⟨hEi, hBi.congr hb, ?_⟩
  rwa [integral_congr_ae hb] at hid

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
