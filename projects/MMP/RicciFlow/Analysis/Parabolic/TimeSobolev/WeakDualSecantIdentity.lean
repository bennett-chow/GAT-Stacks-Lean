/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakDualTranslation
import RicciFlow.Analysis.MeasureTheory.IntegrableEnergyTransport

/-! # Weak dual energy identity from two-sided secants -/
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

private lemma limit_zero_of_signed {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (hs : ∀ᶠ h : ℝ in 𝓝[≠] 0, 0 ≤ h * f h) : a = 0 := by
  have hp : 0 ≤ a := by
    apply ge_of_tendsto (hf.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with h hh hhpos
    change 0 < h at hhpos
    exact nonneg_of_mul_nonneg_right hh hhpos
  have hn : a ≤ 0 := by
    apply le_of_tendsto (hf.mono_left (nhdsLT_le_nhdsNE 0))
    filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with h hh hhneg
    change h < 0 at hhneg
    nlinarith
  exact le_antisymm hn hp

/-- The two signs of a secant force the weak energy identity once its correction converges. -/
theorem timeH1.chain_identity_of_secant
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : ℝ} (hT : 0 < T) (p : timeH1 (X →L[ℝ] ℝ) T) (W : timeL2 X T)
    (e : ℝ → ℝ) (he : Integrable e volume)
    (hcross : (fun t => p.toFun t (W t)) =ᵐ[timeMeasure T] e)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) (hηn : ∀ t, 0 ≤ η t)
    (C : ℝ → ℝ → ℝ) (ell : ℝ)
    (hCi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * C h t) (timeMeasure T))
    (hClim : Tendsto (fun h : ℝ => ∫ t, η t * C h t ∂timeMeasure T)
      (𝓝[≠] 0) (𝓝 ell))
    (hsec : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂timeMeasure T, t ∈ tsupport η →
      2 * p.toFun t ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * C h t) :
    Integrable (fun t => _root_.deriv η t * e t) (timeMeasure T) ∧
    Integrable (fun t => η t * p.deriv t (W t)) (timeMeasure T) ∧
    (∫ t, _root_.deriv η t * e t ∂timeMeasure T) +
      2 * (∫ t, η t * p.deriv t (W t) ∂timeMeasure T) + ell = 0 := by
  let A := ∫ t, _root_.deriv η t * e t ∂timeMeasure T
  let B := ∫ t, η t * p.deriv t (W t) ∂timeMeasure T
  let V := fun h t => η t * p.toFun t
    (h⁻¹ • ((Icc (0 : ℝ) T).indicator W (t + h) - (Icc (0 : ℝ) T).indicator W t))
  let E := fun h t => η t * ((e (t + h) - e t) / h)
  let Q := fun h t => η t * C h t
  have hηK : tsupport η ⊆ Icc (0 : ℝ) T := hηs.trans Ioo_subset_Icc_self
  have hηdK : tsupport (_root_.deriv η) ⊆ Icc (0 : ℝ) T :=
    tsupport_deriv_subset.trans hηK
  obtain ⟨hEi, hEall, hElim⟩ := integrable_energy_time_transport e he η hη hηc
  have hA : A = ∫ t, _root_.deriv η t * e t := cutoff_integral hηdK e
  have hEeq (h : ℝ) : (∫ t, E h t ∂timeMeasure T) = ∫ t, E h t :=
    cutoff_integral hηK _
  have hElim' : Tendsto (fun h => ∫ t, E h t ∂timeMeasure T) (𝓝[≠] 0) (𝓝 (-A)) := by
    simpa only [hEeq, hA, E] using hElim
  obtain ⟨_hPi, hBi, hVi, hVlim⟩ := p.dual_translation_limit hT W η hη hηc hηs
  have hcrossI : (∫ t, _root_.deriv η t * p.toFun t (W t) ∂timeMeasure T) = A := by
    apply integral_congr_ae
    filter_upwards [hcross] with t ht
    rw [ht]
  rw [hcrossI] at hVlim
  change Tendsto (fun h => ∫ t, V h t ∂timeMeasure T) (𝓝[≠] 0) (𝓝 (-(A + B))) at hVlim
  let R := fun h => (∫ t, E h t ∂timeMeasure T) + (∫ t, Q h t ∂timeMeasure T) -
    2 * (∫ t, V h t ∂timeMeasure T)
  have hRlim : Tendsto R (𝓝[≠] 0) (𝓝 (A + 2 * B + ell)) := by
    have hh := (hElim'.add hClim).sub (hVlim.const_mul 2)
    convert hh using 1
    congr 1
    ring
  have hRsign : ∀ᶠ h : ℝ in 𝓝[≠] 0, 0 ≤ h * R h := by
    filter_upwards [hCi, hsec, self_mem_nhdsWithin] with h hQ hsec' hh
    have hne : h ≠ 0 := hh
    have hiE : Integrable (E h) (timeMeasure T) := (hEall h).restrict
    have hiV : Integrable (V h) (timeMeasure T) := hVi h
    have hpoint : ∀ᵐ t ∂timeMeasure T, 0 ≤ h * (E h t + Q h t - 2 * V h t) := by
      filter_upwards [hsec'] with t ht
      by_cases htη : t ∈ tsupport η
      · have hw := mul_le_mul_of_nonneg_left (ht htη) (hηn t)
        have heq : h * (E h t + Q h t - 2 * V h t) =
            η t * (e (t + h) - e t + h * C h t -
              2 * p.toFun t ((Icc (0 : ℝ) T).indicator W (t + h) -
                (Icc (0 : ℝ) T).indicator W t)) := by
          dsimp only [E, Q, V]
          rw [map_smul, smul_eq_mul]
          field_simp
        rw [heq]
        nlinarith
      · simp only [E, Q, V, image_eq_zero_of_notMem_tsupport htη, zero_mul,
          add_zero, sub_self, mul_zero, le_refl]
    have hnonneg := integral_nonneg_of_ae hpoint
    dsimp only [Q] at hnonneg
    have hsplit := integral_sub (hiE.add hQ) (hiV.const_mul 2)
    simp only [Pi.add_apply] at hsplit
    have hadd := integral_add hiE hQ
    rw [integral_const_mul, hsplit, hadd, integral_const_mul] at hnonneg
    exact hnonneg
  exact ⟨hEi.restrict, hBi, limit_zero_of_signed hRlim hRsign⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
