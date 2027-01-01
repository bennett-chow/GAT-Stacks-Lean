/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.RawTestSecantIdentity

/-! # Signed chain identity for relative Sobolev tests -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Relative equations suffice for signed chain identities of admitted relative tests. -/
theorem timeH1.chain_identity_of_relative_secant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (hT : 0 < T) (R : Submodule ℝ X)
    (m f : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (u : ℝ → X)
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.toFun t z = m t (u t) z)
    (hd : ∀ᵐ t ∂timeMeasure T, ∀ z ∈ R, p.deriv t z = f t (u t) z)
    (W : ℝ → X) (hW : MemLp W 2 volume) (hWR : ∀ᵐ t ∂volume, W t ∈ R)
    (e : ℝ → ℝ) (he : Integrable e volume)
    (hcross : (fun t => m t (u t) (W t)) =ᵐ[timeMeasure T] e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηn : ∀ t, 0 ≤ η t)
    (C : ℝ → ℝ → ℝ) (ell : ℝ)
    (hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) volume)
    (hClim : Tendsto (fun h : ℝ => ∫ t, η t * C h t) (𝓝[≠] 0) (𝓝 ell))
    (hsec : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * m t (u t) ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t) :
    Integrable (fun t => _root_.deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * f t (u t) (W t)) (timeMeasure T) ∧
    (∫ t, _root_.deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * f t (u t) (W t) ∂timeMeasure T) + ell = 0
 := by
  have hcrossP : (fun t => p.toFun t (W t)) =ᵐ[timeMeasure T] e := by
    filter_upwards [hp, ae_restrict_of_ae hWR, hcross] with t hpt hwt hct
    exact (hpt _ hwt).trans hct
  have hind (t : ℝ) (ht : W t ∈ R) : (Icc (0 : ℝ) T).indicator W t ∈ R := by
    by_cases hmem : t ∈ Icc (0 : ℝ) T
    · simpa only [indicator_of_mem hmem] using ht
    · simp only [indicator_of_notMem hmem, R.zero_mem]
  have hshift (h : ℝ) : ∀ᵐ t ∂volume, W (t + h) ∈ R :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hWR
  have hpR : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ z ∈ R, p.toFun t z = m t (u t) z := (ae_restrict_iff' measurableSet_Icc).mp hp
  have hsecP : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * p.toFun t ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t := by
    filter_upwards [hsec] with h hh
    filter_upwards [hpR, hh, hWR, hshift h] with t hpt hst hw₀ hw₁
    intro ht
    rw [hpt (Ioo_subset_Icc_self (hηs ht)) _
      (R.sub_mem (hind (t + h) hw₁) (hind t hw₀))]
    exact hst ht
  obtain ⟨hEi, hBi, hId⟩ := p.chain_identity_of_raw_secant hT W hW e he hcrossP
    η hη hηc hηs hηn C ell hCi hClim hsecP
  have hflux : (fun t => η t * p.deriv t (W t)) =ᵐ[timeMeasure T]
      fun t => η t * f t (u t) (W t) := by
    filter_upwards [hd, ae_restrict_of_ae hWR] with t hdt hwt
    rw [hdt _ hwt]
  refine ⟨hEi, hBi.congr hflux, ?_⟩
  rwa [integral_congr_ae hflux] at hId

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
