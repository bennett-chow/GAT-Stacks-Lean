/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Integral.LocalTransport
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Local conservation of pushforward measures controls actual occupation
integrals for a.e.-measurable costs, including endpoint-pair costs. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace RicciFlow.MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Local equality of pushforward measures gives domination of the
actual pushforward of any smaller starting region. -/
theorem map_restrict_le_of_map_restrict_eq
    {Φ : α → α} (hΦ : MeasurableEmbedding Φ) {A B : Set α}
    (hmap : (Measure.map Φ μ).restrict B = μ.restrict B) (hAB : MapsTo Φ A B) :
    Measure.map Φ (μ.restrict A) ≤ μ.restrict B := by
  calc
    _ ≤ Measure.map Φ (μ.restrict (Φ ⁻¹' B)) :=
      Measure.map_mono (Measure.restrict_mono_set μ hAB) hΦ.measurable
    _ = (Measure.map Φ μ).restrict B := (hΦ.restrict_map μ B).symm
    _ = _ := hmap

/-- Local pushforward conservation pulls a.e.-measurable costs through the
whole time-space family. No measurable representative of a minimizing
geodesic is imposed on a geometric consumer. -/
theorem aemeasurable_comp_of_map_restrict_eq [SFinite μ]
    {Φ : ℝ → α → α} (hjoint : Measurable (fun tx : ℝ × α => Φ tx.1 tx.2))
    {A B : Set α} {a b : ℝ}
    (hΦ : ∀ t ∈ Icc a b, MeasurableEmbedding (Φ t))
    (hmap : ∀ t ∈ Icc a b, (Measure.map (Φ t) μ).restrict B = μ.restrict B)
    (hAB : ∀ t ∈ Icc a b, MapsTo (Φ t) A B)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict B)) :
    AEMeasurable (fun tx : ℝ × α => f (Φ tx.1 tx.2))
      ((volume.restrict (Icc a b)).prod (μ.restrict A)) := by
  have hq : Measure.QuasiMeasurePreserving (fun tx : ℝ × α => Φ tx.1 tx.2)
      ((volume.restrict (Icc a b)).prod (μ.restrict A)) (μ.restrict B) := by
    apply QuasiMeasurePreserving.prod_of_right hjoint
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
    exact ⟨(hΦ t ht).measurable,
      (map_restrict_le_of_map_restrict_eq (hΦ t ht) (hmap t ht) (hAB t ht)).absolutelyContinuous⟩
  exact hf.comp_quasiMeasurePreserving hq

/-- The occupation bound remains valid for actual a.e.-measurable costs,
as required by canonical minimizing-segment Hessian integrals. -/
theorem setLIntegral_occupation_le_of_map_restrict_eq_ae [SFinite μ]
    {Φ : ℝ → α → α} (hjoint : Measurable (fun tx : ℝ × α => Φ tx.1 tx.2))
    {A B : Set α} {a b : ℝ}
    (hΦ : ∀ t ∈ Icc a b, MeasurableEmbedding (Φ t))
    (hmap : ∀ t ∈ Icc a b, (Measure.map (Φ t) μ).restrict B = μ.restrict B)
    (hAB : ∀ t ∈ Icc a b, MapsTo (Φ t) A B)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict B)) :
    (∫⁻ x in A, ∫⁻ t in Icc a b, f (Φ t x) ∂volume ∂μ) ≤
      ENNReal.ofReal (b - a) * ∫⁻ x in B, f x ∂μ := by
  have hm := aemeasurable_comp_of_map_restrict_eq hjoint hΦ hmap hAB hf
  have hswap := lintegral_lintegral_swap (μ := μ.restrict A)
    (ν := volume.restrict (Icc a b)) (f := fun x t => f (Φ t x)) hm.prod_swap
  rw [hswap]
  calc
    _ ≤ ∫⁻ _t in Icc a b, ∫⁻ x in B, f x ∂μ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact setLIntegral_comp_le_of_map_restrict_eq (hΦ t ht) (hmap t ht) (hAB t ht) f
    _ = _ := by rw [setLIntegral_const, Real.volume_Icc, mul_comm]

/-- Product endpoint transport retains the same local measure identity. -/
theorem map_prod_restrict_prod_eq [SFinite μ]
    {Φ : α → α} (hΦ : MeasurableEmbedding Φ) {B : Set α}
    (hmap : (Measure.map Φ μ).restrict B = μ.restrict B) :
    (Measure.map (Prod.map Φ Φ) (μ.prod μ)).restrict (B ×ˢ B) = (μ.prod μ).restrict (B ×ˢ B) := by
  rw [← Measure.map_prod_map μ μ hΦ.measurable hΦ.measurable,
    ← Measure.prod_restrict, hmap, Measure.prod_restrict]
end RicciFlow.MeasureTheory
