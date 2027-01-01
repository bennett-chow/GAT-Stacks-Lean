/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallMean

/-! # Joint volume of points on straight chords -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Push forward ordinary volume on both endpoints and unit time.
Always use the endpoint whose coefficient is at least one half. -/
def nativeChordMeasureContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (B : Set E), MeasurableSet B → Convex ℝ B → ρ B ≠ ⊤ →
    let ν := ρ.restrict B
    let τ := volume.restrict (Icc (0 : ℝ) 1)
    let f := fun a : (E × E) × ℝ => a.1.1 + a.2 • (a.1.2 - a.1.1)
    Measure.map f ((ν.prod ν).prod τ) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ρ B) • ν

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]

private theorem heavy_end {B : Set E} (hB : MeasurableSet B) (A : Set E)
    (hA : MeasurableSet A) (u : E) (s : ℝ) (hs : 1 / 2 ≤ s)
    (h : MapsTo (fun x => u + s • x) B B) :
    ρ.restrict B ((fun x => u + s • x) ⁻¹' A) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ρ.restrict B A := by
  have hs0 : 0 < s := by linarith
  have hsi : s⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hs0).mpr (by linarith)
  rw [Measure.restrict_apply' hB, Measure.restrict_apply hA]
  have hi : ((fun x => u + s • x) ⁻¹' A) ∩ B ⊆
      (s • ·) ⁻¹' ((u + ·) ⁻¹' (A ∩ B)) :=
    fun _ hx => ⟨hx.1, h hx.2⟩
  refine (measure_mono hi).trans ?_
  rw [Measure.addHaar_preimage_smul ρ hs0.ne', measure_preimage_add, abs_of_pos (by positivity),
    ← inv_pow]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hsi _)) _

private theorem chord_slice {B : Set E} (hB : MeasurableSet B) (hv : Convex ℝ B)
    (hb : ρ B ≠ ⊤) (A : Set E) (hA : MeasurableSet A) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let ν := ρ.restrict B
    (ν.prod ν) ((fun a : E × E => a.1 + t • (a.2 - a.1)) ⁻¹' A) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ρ B * ν A := by
  intro ν
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb
  have hpre : MeasurableSet ((fun a : E × E => a.1 + t • (a.2 - a.1)) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  have ha : ∀ᵐ x ∂ν, x ∈ B := ae_restrict_mem hB
  have hmass : ν univ = ρ B := by simp [ν]
  have hh : ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ρ B * ν A =
      ∫⁻ _ : E, ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ν A ∂ν := by
    rw [lintegral_const, hmass, mul_right_comm]
  rw [hh]
  rcases le_total (1 / 2 : ℝ) t with h | h
  · rw [Measure.prod_apply hpre]
    apply lintegral_mono_ae
    filter_upwards [ha] with x hx
    have eq : (fun y : E => x + t • (y - x)) = fun y => (1 - t) • x + t • y := by
      ext y
      module
    change ν ((fun y : E => x + t • (y - x)) ⁻¹' A) ≤ _
    rw [eq]
    apply heavy_end ρ hB A hA _ _ h
    rw [← eq]
    exact fun _ hy => hv.add_smul_sub_mem hx hy ht
  · rw [Measure.prod_apply_symm hpre]
    apply lintegral_mono_ae
    filter_upwards [ha] with y hy
    have eq : (fun x : E => x + t • (y - x)) = fun x => t • y + (1 - t) • x := by
      ext x
      module
    change ν ((fun x : E => x + t • (y - x)) ⁻¹' A) ≤ _
    rw [eq]
    apply heavy_end ρ hB A hA _ _ (by linarith)
    rw [← eq]
    exact fun _ hx => hv.add_smul_sub_mem hx hy ht

/-- Control the pushforward on the full time interval. There is no
division by t at zero or by 1−t at one. -/
theorem native_chord_measure : nativeChordMeasureContract := by
  intro X _ _ _ _ _ μ _ B hB hv hb ν τ f
  have hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hb
  have hτ : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hf : Measurable f := by unfold f; fun_prop
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.prod_apply_symm (hA.preimage hf), Measure.smul_apply,
    smul_eq_mul]
  have hu : τ univ = 1 := by simp [τ]
  let K := ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ X) * μ B * ν A
  have he : K = ∫⁻ _ : ℝ, K ∂τ := by rw [lintegral_const, hu, mul_one]
  refine le_trans ?_ he.ge
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    chord_slice μ hB hv hb A hA t ht)

end DifferentialGeometry.PDE.RicciFlow
end
