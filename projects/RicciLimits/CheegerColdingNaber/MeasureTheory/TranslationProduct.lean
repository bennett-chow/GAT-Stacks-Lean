/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Real translation invariance gives an actual Lebesgue product measure.
Haar uniqueness on transverse restrictions and compact exhaustion handle zero
and infinite transverse mass. This is a measure-theoretic endpoint of CC I
Proposition1.35, not its missing directional geometric comparison. -/

noncomputable section
namespace MeasureTheory.Measure
open Set Metric
open scoped ENNReal
variable {Y : Type*} [MeasurableSpace Y]

private theorem slice_map_apply (μ : Measure (ℝ × Y)) (S : Set Y)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (μ.restrict (univ ×ˢ S)).map Prod.fst A = μ (A ×ˢ S) := by
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext x
  simp

variable [MetricSpace Y]

/-- On a relatively compact measurable transverse set, translation invariance
gives exact rectangle masses with normalization from the unit half-open strip. -/
theorem measure_rectangle_of_translation_invariant
    (μ : Measure (ℝ × Y)) [IsFiniteMeasureOnCompacts μ]
    (hinv : ∀ t : ℝ, μ.map (fun x : ℝ × Y => (t + x.1, x.2)) = μ)
    {S : Set Y} (hS : MeasurableSet S) (hSc : IsCompact (closure S))
    {A : Set ℝ} (hA : MeasurableSet A) :
    μ (A ×ˢ S) = volume A * μ (Ioc (0 : ℝ) 1 ×ˢ S) := by
  let ρ : Measure ℝ := (μ.restrict (univ ×ˢ S)).map Prod.fst
  have happly {B : Set ℝ} (hB : MeasurableSet B) : ρ B = μ (B ×ˢ S) :=
    slice_map_apply μ S hB
  let : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK => by
    rw [happly hK.measurableSet]
    exact (measure_mono (prod_mono_right subset_closure)).trans_lt
      (hK.prod hSc).measure_lt_top⟩
  let : IsAddLeftInvariant ρ := ⟨fun t => by
    ext B hB
    rw [Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => t + x)) hB,
      happly ((by fun_prop : Measurable (fun x : ℝ => t + x)) hB), happly hB]
    have hh := congrArg (fun m : Measure (ℝ × Y) => m (B ×ˢ S)) (hinv t)
    rw [Measure.map_apply (by fun_prop) (hB.prod hS)] at hh
    exact hh⟩
  have hhaar := isAddLeftInvariant_eq_smul ρ volume
  have hone := congrArg (fun m : Measure ℝ => m (Ioc (0 : ℝ) 1)) hhaar
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one] at hone
  rw [← happly hA, hhaar, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← hone, happly measurableSet_Ioc, mul_comm]

/-- Translation invariance in the real factor gives an actual product measure,
with transverse normalization obtained from the unit half-open strip. -/
theorem eq_volume_prod_of_translation_invariant [BorelSpace Y] [ProperSpace Y] [Nonempty Y]
    (μ : Measure (ℝ × Y)) [IsFiniteMeasureOnCompacts μ]
    (hinv : ∀ t : ℝ, μ.map (fun x : ℝ × Y => (t + x.1, x.2)) = μ) :
    μ = volume.prod ((μ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd) := by
  let ν : Measure Y := (μ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd
  have hν {S : Set Y} (hS : MeasurableSet S) : ν S = μ (Ioc (0 : ℝ) 1 ×ˢ S) := by
    rw [show ν = (μ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
    congr 1
    ext x
    simp [and_comm]
  let : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [hν hK.measurableSet]
    exact (measure_mono (prod_mono_left Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod hK).measure_lt_top⟩
  have : SigmaFinite ν := inferInstance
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
  have hrect (n : ℕ) : μ (A ×ˢ Sₙ n) = volume A * ν (Sₙ n) := by
    have hm : MeasurableSet (Sₙ n) := hS.inter measurableSet_closedBall
    rw [hν hm]
    exact measure_rectangle_of_translation_invariant μ hinv hm
      ((isCompact_closedBall y (n : ℝ)).of_isClosed_subset isClosed_closure
        (closure_minimal inter_subset_right isClosed_closedBall)) hA
  calc
    μ (A ×ˢ S) = ⨆ n, μ (A ×ˢ Sₙ n) := by
      rw [← hcover, prod_iUnion]
      exact (show Monotone (fun n => A ×ˢ Sₙ n) from
        fun _ _ h => prod_mono_right (hmono h)).measure_iUnion
    _ = ⨆ n, volume A * ν (Sₙ n) := by simp only [hrect]
    _ = volume A * ν S := by
      rw [← ENNReal.mul_iSup, ← hmono.measure_iUnion, hcover]
end MeasureTheory.Measure
