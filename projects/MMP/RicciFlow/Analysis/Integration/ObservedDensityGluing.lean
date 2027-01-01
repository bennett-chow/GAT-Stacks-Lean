/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Countable gluing of observed nonnegative measurable densities -/
noncomputable section
open Filter MeasureTheory Set
namespace MeasureTheory

/-- Glue countably observed nonnegative densities, uniquely modulo the original null sets. -/
theorem exists_observed_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (η f : ℕ → X → ℝ) (hη : ∀ n, Measurable (η n)) (hf : ∀ n, Measurable (f n))
    (hcover : ∀ x, ∃ n, η n x ≠ 0)
    (hnonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hpair : ∀ i j, (fun x => (η i x * η j x) * f i x)
      =ᵐ[μ] fun x => (η i x * η j x) * f j x) :
    ∃ G : X → ℝ, Measurable G ∧ (∀ᵐ x ∂μ, 0 ≤ G x) ∧
      (∀ n, (fun x => η n x * G x) =ᵐ[μ] fun x => η n x * f n x) ∧
      ∀ G' : X → ℝ,
        (∀ n, (fun x => η n x * G' x) =ᵐ[μ] fun x => η n x * f n x) → G' =ᵐ[μ] G := by
  classical
  let N := fun x => Nat.find (hcover x)
  let G := fun x => f (N x) x
  have hN (x : X) : η (N x) x ≠ 0 := Nat.find_spec (hcover x)
  have hG : Measurable G :=
    Measurable.find hf (fun n => (measurableSet_eq_fun (hη n) measurable_const).compl) hcover
  have hgp : ∀ᵐ x ∂μ, 0 ≤ G x := by
    filter_upwards [ae_all_iff.mpr hnonneg] with x hx
    exact hx (N x)
  have hobs (n : ℕ) : (fun x => η n x * G x) =ᵐ[μ] fun x => η n x * f n x := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hpair i))] with x hx
    apply mul_left_cancel₀ (hN x)
    simpa only [G, mul_assoc] using hx (N x) n
  refine ⟨G, hG, hgp, hobs, ?_⟩
  intro G' hG'
  filter_upwards [ae_all_iff.mpr hG', ae_all_iff.mpr hobs] with x hx hy
  exact mul_left_cancel₀ (hN x) ((hx (N x)).trans (hy (N x)).symm)
end MeasureTheory
end
