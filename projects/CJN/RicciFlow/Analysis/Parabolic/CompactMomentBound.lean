/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Integration.LpLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Pointwise limits of compact spacetime moments

Full support and a compact spatial buffer allow passage from uniformly bounded
localized moments, with exponents tending to infinity, to a pointwise bound
on the inner open cylinder. Integrability and the product-measure transport
are proved from continuity and compactness. The time endpoints are excluded.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace DifferentialGeometry.Analysis.Parabolic

/-- Pointwise passage from compactly localized iterated spacetime moments.
The spatial measure has full support; the time endpoints are excluded. -/
theorem le_on_cylinder_of_compact_moments
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsLocallyFiniteMeasure μ] [SFinite μ] [μ.IsOpenPosMeasure]
    {K S : Set X} (hK : IsCompact K) (hS : IsOpen S) (hSK : S ⊆ K)
    {χ : ℕ → X → ℝ} (hχ : ∀ k, Continuous (χ k))
    (hsupp : ∀ k, tsupport (χ k) ⊆ K)
    (hone : ∀ k, EqOn (χ k) (fun _ => 1) S)
    {u : ℝ → X → ℝ} {a τ b C : ℝ} {t p : ℕ → ℝ}
    (haτ : a ≤ τ) (hτb : τ ≤ b)
    (ht : ∀ k, a ≤ t k ∧ t k ≤ τ)
    (hu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Icc a b ×ˢ univ))
    (hnonneg : ∀ s ∈ Icc a b, ∀ x, 0 ≤ u s x)
    (hC : 0 ≤ C) (hp : ∀ k, 0 < p k) (hptop : Tendsto p atTop atTop)
    (hbound : ∀ k,
      (∫ s in t k..b, ∫ x, χ k x ^ 2 * u s x ^ p k ∂μ) ^ (1 / p k) ≤ C) :
    ∀ s ∈ Ioo τ b, ∀ x ∈ S, u s x ≤ C := by
  let ν := (volume : Measure ℝ).prod μ
  let Q := Ioo τ b ×ˢ S
  let T := Icc a b ×ˢ K
  let f := fun z : ℝ × X => |u z.1 z.2|
  have hT : IsCompact T := isCompact_Icc.prod hK
  have hQT : Q ⊆ T := fun z hz => ⟨⟨haτ.trans hz.1.1.le, hz.1.2.le⟩, hSK hz.2⟩
  have hQ : IsOpen Q := isOpen_Ioo.prod hS
  have hTdomain : T ⊆ Icc a b ×ˢ (univ : Set X) := fun _ hz => ⟨hz.1, trivial⟩
  let : IsFiniteMeasure (ν.restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hQT).trans_lt hT.measure_lt_top))
  have hf : ContinuousOn f T := hu.abs.mono hTdomain
  have hfi (k : ℕ) : IntegrableOn (fun z => f z ^ p k) Q ν :=
    ((hf.rpow_const (fun _ _ => Or.inr (hp k).le)).integrableOn_compact hT).mono_set hQT
  have hmoment (k : ℕ) : (∫ z in Q, f z ^ p k ∂ν) ≤ C ^ p k := by
    let w := fun z : ℝ × X => χ k z.2 ^ 2 * u z.1 z.2 ^ p k
    let Ω := Ioc (t k) b ×ˢ (univ : Set X)
    have hΩ : MeasurableSet Ω := measurableSet_Ioc.prod MeasurableSet.univ
    have hΩt (z : ℝ × X) (hz : z ∈ Ω) : z.1 ∈ Icc a b :=
      ⟨(ht k).1.trans hz.1.1.le, hz.1.2⟩
    have hwc : ContinuousOn w (Icc a b ×ˢ univ) :=
      (((hχ k).comp continuous_snd).pow 2).continuousOn.mul
        (hu.rpow_const (fun _ _ => Or.inr (hp k).le))
    have hwi : IntegrableOn w Ω ν :=
      ((hwc.mono hTdomain).integrableOn_compact hT).of_forall_sdiff_eq_zero hΩ (by
        intro z hz
        have hx : z.2 ∉ K := fun hx => hz.2 ⟨hΩt z hz.1, hx⟩
        have hzχ : χ k z.2 = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (hsupp k h))
        simp only [w, hzχ, zero_pow (by decide : 2 ≠ 0), zero_mul])
    have hQΩ : Q ⊆ Ω := fun z hz =>
      ⟨⟨(ht k).2.trans_lt hz.1.1, hz.1.2.le⟩, trivial⟩
    have hle : (∫ z in Q, f z ^ p k ∂ν) ≤ ∫ z in Ω, w z ∂ν := by
      have heq : (∫ z in Q, f z ^ p k ∂ν) = ∫ z in Q, w z ∂ν := by
        apply setIntegral_congr_fun hQ.measurableSet
        intro z hz
        dsimp only [f, w]
        rw [hone k hz.2, one_pow, one_mul,
          abs_of_nonneg (hnonneg z.1 ⟨haτ.trans hz.1.1.le, hz.1.2.le⟩ z.2)]
      rw [heq]
      apply setIntegral_mono_set hwi _ hQΩ.eventuallySubset
      filter_upwards [ae_restrict_mem hΩ] with z hz
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hnonneg z.1 (hΩt z hz) z.2) _)
    have hprod : Integrable w ((volume.restrict (Ioc (t k) b)).prod μ) := by
      rwa [Measure.restrict_prod_eq_prod_univ]
    have heq : (∫ z in Ω, w z ∂ν) = ∫ s in t k..b, ∫ x, χ k x ^ 2 * u s x ^ p k ∂μ := by
      rw [intervalIntegral.integral_of_le ((ht k).2.trans hτb)]
      simpa only [Measure.restrict_prod_eq_prod_univ, ν, Ω, w] using (integral_prod w hprod)
    rw [heq] at hle
    let L := ∫ s in t k..b, ∫ x, χ k x ^ 2 * u s x ^ p k ∂μ
    have hL : 0 ≤ L := intervalIntegral.integral_nonneg ((ht k).2.trans hτb) fun s hs =>
      integral_nonneg fun x => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (hnonneg s ⟨(ht k).1.trans hs.1, hs.2⟩ x) _)
    have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hL _) (hbound k) (hp k).le
    rw [← Real.rpow_mul hL, one_div_mul_cancel (hp k).ne', Real.rpow_one] at hpower
    exact hle.trans hpower
  have H := Integration.le_on_open_of_integral_rpow_le (μ := ν) hQ hC hp hptop
    (hu.abs.mono (hQT.trans hTdomain))
    (fun z => abs_nonneg _) hfi hmoment
  intro s hs x hx
  have h := H (s, x) ⟨hs, hx⟩
  simpa only [f, abs_of_nonneg (hnonneg s ⟨haτ.trans hs.1.le, hs.2.le⟩ x)] using h
end DifferentialGeometry.Analysis.Parabolic
