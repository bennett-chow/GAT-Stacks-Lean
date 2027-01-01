/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Nonnegative exhaustion with one joint mass and action bound -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace MeasureTheory

/-- Exhaust nonnegative energy while preserving one fixed joint mass/source bound. -/
theorem integrable_exhaustion_joint_budget {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η : ℕ → X → ℝ) (f : X → ℝ)
    (hf : Measurable f) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hη : ∀ n x, η n x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ x, Tendsto (fun n => η n x) atTop (𝓝 1))
    (hi : ∀ n, Integrable (fun x => η n x * f x) μ)
    (mass source : ℝ)
    (hb : ∀ n, mass + 2 * (∫ x, η n x * f x ∂μ) ≤ source) :
    Integrable f μ ∧ mass + 2 * (∫ x, f x ∂μ) ≤ source := by
  have hn (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ η n x * f x :=
    hnonneg.mono fun x hx => mul_nonneg (hη n x).1 hx
  let C := (source - mass) / 2
  have hC : 0 ≤ C := by
    have hn0 := integral_nonneg_of_ae (hn 0)
    have hb0 := hb 0
    dsimp only [C]
    linarith
  have hbound (n : ℕ) : (∫⁻ x, ENNReal.ofReal (η n x * f x) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    apply ENNReal.ofReal_le_ofReal
    have hbn := hb n
    dsimp only [C]
    linarith
  have hpoint (x : X) :
      liminf (fun n => ENNReal.ofReal (η n x * f x)) atTop = ENNReal.ofReal (f x) := by
    apply Tendsto.liminf_eq
    apply ENNReal.tendsto_ofReal
    simpa only [one_mul] using (hlim x).mul_const (f x)
  have hfat : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (η n x * f x)) atTop ∂μ := by
        simp only [hpoint]
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (η n x * f x) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C :=
        liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnonneg).mpr (hfat.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnonneg] at hfat
  have hreal := (ENNReal.ofReal_le_ofReal_iff hC).mp hfat
  dsimp only [C] at hreal
  linarith
end MeasureTheory
end
