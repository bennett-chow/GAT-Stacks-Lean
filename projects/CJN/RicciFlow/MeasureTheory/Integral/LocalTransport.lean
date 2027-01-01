/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Local pushforward identities control actual transported mass, endpoint-pair
integrals, and time occupation. Spatial inclusion and parameter measurability
are retained explicitly. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RicciFlow.MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Local equality of the actual pushforward measure bounds the transported
mass from any set whose image stays in the comparison set. -/
theorem setLIntegral_comp_le_of_map_restrict_eq
    {Φ : α → α} (hΦ : MeasurableEmbedding Φ) {A B : Set α}
    (hmap : (Measure.map Φ μ).restrict B = μ.restrict B) (hAB : MapsTo Φ A B)
    (f : α → ℝ≥0∞) : (∫⁻ x in A, f (Φ x) ∂μ) ≤ ∫⁻ x in B, f x ∂μ := by
  calc
    _ ≤ ∫⁻ x in Φ ⁻¹' B, f (Φ x) ∂μ := lintegral_mono_set hAB
    _ = ∫⁻ x in B, f x ∂Measure.map Φ μ := by
      rw [hΦ.restrict_map μ B, hΦ.lintegral_map]
    _ = _ := by rw [hmap]

/-- The same actual transport bounds endpoint-pair integrals without
requiring a measurable choice of paths between those endpoints. -/
theorem setLIntegral_pair_comp_le_of_map_restrict_eq
    {Φ : α → α} (hΦ : MeasurableEmbedding Φ) {A B : Set α}
    (hmap : (Measure.map Φ μ).restrict B = μ.restrict B) (hAB : MapsTo Φ A B)
    (f : α → α → ℝ≥0∞) :
    (∫⁻ x in A, ∫⁻ y in A, f (Φ x) (Φ y) ∂μ ∂μ) ≤
      ∫⁻ x in B, ∫⁻ y in B, f x y ∂μ ∂μ := by
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, f (Φ x) y ∂μ ∂μ :=
      lintegral_mono fun x => setLIntegral_comp_le_of_map_restrict_eq hΦ hmap hAB (f (Φ x))
    _ ≤ _ := setLIntegral_comp_le_of_map_restrict_eq hΦ hmap hAB
      (fun x => ∫⁻ y in B, f x y ∂μ)
/-- The actual integrated occupation of a family of local transports is
bounded by elapsed time times the comparison-region mass. -/
theorem setLIntegral_occupation_le_of_map_restrict_eq [SFinite μ]
    {Φ : ℝ → α → α} (hjoint : Measurable (fun tx : ℝ × α => Φ tx.1 tx.2))
    {A B : Set α} {a b : ℝ}
    (hΦ : ∀ t ∈ Icc a b, MeasurableEmbedding (Φ t))
    (hmap : ∀ t ∈ Icc a b, (Measure.map (Φ t) μ).restrict B = μ.restrict B)
    (hAB : ∀ t ∈ Icc a b, MapsTo (Φ t) A B)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in A, ∫⁻ t in Icc a b, f (Φ t x) ∂volume ∂μ) ≤
      ENNReal.ofReal (b - a) * ∫⁻ x in B, f x ∂μ := by
  have hm : Measurable (fun tx : ℝ × α => f (Φ tx.1 tx.2)) := hf.comp hjoint
  have hswap := lintegral_lintegral_swap (μ := μ.restrict A)
    (ν := volume.restrict (Icc a b)) (f := fun x t => f (Φ t x))
    (show AEMeasurable (Function.uncurry (fun x t => f (Φ t x)))
      ((μ.restrict A).prod (volume.restrict (Icc a b))) from
      (hm.comp measurable_swap).aemeasurable)
  rw [hswap]
  calc
    _ ≤ ∫⁻ _t in Icc a b, ∫⁻ x in B, f x ∂μ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact setLIntegral_comp_le_of_map_restrict_eq (hΦ t ht) (hmap t ht) (hAB t ht) f
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm]

end RicciFlow.MeasureTheory
