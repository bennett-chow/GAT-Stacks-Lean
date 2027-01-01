/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.TranslationProduct
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Tactic

/-! Translation invariance in a proper normed group identifies the original product measure. -/
noncomputable section
namespace MeasureTheory.Measure
open Set Metric
open scoped ENNReal
variable {C Y : Type*} [NormedAddCommGroup C] [ProperSpace C]
  [MeasurableSpace C] [BorelSpace C] [MeasurableSpace Y] [MetricSpace Y]

omit [NormedAddCommGroup C] [ProperSpace C] [BorelSpace C] [MetricSpace Y] in
private theorem haar_slice_map_apply (μ : Measure (C × Y)) (S : Set Y)
    {A : Set C} (hA : MeasurableSet A) :
    (μ.restrict (univ ×ˢ S)).map Prod.fst A = μ (A ×ˢ S) := by
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext x
  simp

/-- Original rectangle masses are determined by translation invariance and
one measurable Haar normalization set of finite positive mass. -/
theorem measure_rectangle_of_haar_translation_invariant
    (σ : Measure C) [IsAddHaarMeasure σ]
    (μ : Measure (C × Y)) [IsFiniteMeasureOnCompacts μ]
    (hinv : ∀ t : C, μ.map (fun x : C × Y => (t + x.1, x.2)) = μ)
    {B : Set C} (hB : MeasurableSet B) (hB0 : σ B ≠ 0) (hBt : σ B ≠ ⊤)
    {S : Set Y} (hS : MeasurableSet S) (hSc : IsCompact (closure S))
    {A : Set C} (hA : MeasurableSet A) :
    μ (A ×ˢ S) = σ A * ((σ B)⁻¹ * μ (B ×ˢ S)) := by
  let ρ : Measure C := (μ.restrict (univ ×ˢ S)).map Prod.fst
  have happly {D : Set C} (hD : MeasurableSet D) : ρ D = μ (D ×ˢ S) :=
    haar_slice_map_apply μ S hD
  let : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK => by
    rw [happly hK.measurableSet]
    exact (measure_mono (prod_mono_right subset_closure)).trans_lt
      (hK.prod hSc).measure_lt_top⟩
  let : IsAddLeftInvariant ρ := ⟨fun t => by
    ext D hD
    rw [Measure.map_apply (by fun_prop : Measurable (fun x : C => t + x)) hD,
      happly ((by fun_prop : Measurable (fun x : C => t + x)) hD), happly hD]
    have hh := congrArg (fun m : Measure (C × Y) => m (D ×ˢ S)) (hinv t)
    rw [Measure.map_apply (by fun_prop) (hD.prod hS)] at hh
    exact hh⟩
  have hhaar := isAddLeftInvariant_eq_smul ρ σ
  rw [← happly hA, ← happly hB, hhaar]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm (σ B)⁻¹, ENNReal.inv_mul_cancel hB0 hBt, mul_one, mul_comm]

/-- A locally finite original measure invariant in the proper group factor
is the Haar product with its actual normalized transverse strip measure. -/
theorem eq_haar_prod_of_translation_invariant [BorelSpace Y] [ProperSpace Y] [Nonempty Y]
    (σ : Measure C) [IsAddHaarMeasure σ]
    (μ : Measure (C × Y)) [IsFiniteMeasureOnCompacts μ]
    (hinv : ∀ t : C, μ.map (fun x : C × Y => (t + x.1, x.2)) = μ)
    {B : Set C} (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hB0 : σ B ≠ 0) (hBt : σ B ≠ ⊤) :
    μ = σ.prod ((σ B)⁻¹ • ((μ.restrict (B ×ˢ univ)).map Prod.snd)) := by
  let ν₀ : Measure Y := (μ.restrict (B ×ˢ univ)).map Prod.snd
  let ν : Measure Y := (σ B)⁻¹ • ν₀
  have hν₀ {S : Set Y} (hS : MeasurableSet S) : ν₀ S = μ (B ×ˢ S) := by
    rw [show ν₀ = (μ.restrict (B ×ˢ univ)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
    congr 1
    ext x
    simp [and_comm]
  let : IsFiniteMeasureOnCompacts ν₀ := ⟨fun K hK => by
    rw [hν₀ hK.measurableSet]
    exact (measure_mono (prod_mono_left subset_closure)).trans_lt
      (hBc.prod hK).measure_lt_top⟩
  let : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.smul ν₀ (ENNReal.inv_ne_top.mpr hB0)
  have : SigmaFinite ν := inferInstance
  have hν {S : Set Y} (hS : MeasurableSet S) : ν S = (σ B)⁻¹ * μ (B ×ˢ S) := by
    change ((σ B)⁻¹ • ν₀) S = _
    rw [Measure.smul_apply, smul_eq_mul, hν₀ hS]
  change μ = σ.prod ν
  symm
  apply Measure.prod_eq
  intro A S hA hS
  let y : Y := Classical.choice inferInstance
  let Sₙ : ℕ → Set Y := fun n => S ∩ closedBall y n
  have hmono : Monotone Sₙ := fun n m hnm => inter_subset_inter_right _
    (closedBall_subset_closedBall (by exact_mod_cast hnm))
  have hcover : (⋃ n, Sₙ n) = S := by
    dsimp [Sₙ]
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  have hrect (n : ℕ) : μ (A ×ˢ Sₙ n) = σ A * ν (Sₙ n) := by
    have hm : MeasurableSet (Sₙ n) := hS.inter measurableSet_closedBall
    rw [hν hm]
    exact measure_rectangle_of_haar_translation_invariant σ μ hinv hB hB0 hBt hm
      ((isCompact_closedBall y (n : ℝ)).of_isClosed_subset isClosed_closure
        (closure_minimal inter_subset_right isClosed_closedBall)) hA
  calc
    μ (A ×ˢ S) = ⨆ n, μ (A ×ˢ Sₙ n) := by
      rw [← hcover, prod_iUnion]
      exact (show Monotone (fun n => A ×ˢ Sₙ n) from
        fun _ _ h => prod_mono_right (hmono h)).measure_iUnion
    _ = ⨆ n, σ A * ν (Sₙ n) := by simp only [hrect]
    _ = σ A * ν S := by
      rw [← ENNReal.mul_iSup, ← hmono.measure_iUnion, hcover]
end MeasureTheory.Measure
