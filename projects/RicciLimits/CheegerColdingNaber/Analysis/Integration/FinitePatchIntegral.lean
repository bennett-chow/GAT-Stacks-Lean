/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Explicit integration over finitely many good regions and their complement. -/
noncomputable section
open Set MeasureTheory Function
namespace MeasureTheory

/-- Separate local upper bounds on finitely many disjoint measurable regions
from a bound on their complement. The coefficients use the actual same measure. -/
theorem integral_le_finite_patch_bounds
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (A : ι → Set X) (hA : ∀ j, MeasurableSet (A j))
    (hdis : Pairwise (Disjoint on A)) (K : ι → ℝ) (C : ℝ)
    (hlocal : ∀ j, ∀ᵐ x ∂μ, x ∈ A j → f x ≤ K j)
    (hglobal : ∀ᵐ x ∂μ, x ∉ ⋃ j, A j → f x ≤ C) :
    (∫ x, f x ∂μ) ≤ ∑ j, K j * μ.real (A j) + C * μ.real (⋃ j, A j)ᶜ := by
  have hU : MeasurableSet (⋃ j, A j) := MeasurableSet.iUnion hA
  have hlocalInt (j : ι) : (∫ x in A j, f x ∂μ) ≤ K j * μ.real (A j) := by
    have hh := setIntegral_mono_on_ae hf.integrableOn (integrable_const (K j))
      (hA j) (hlocal j)
    simpa only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm] using hh
  have hbadInt : (∫ x in (⋃ j, A j)ᶜ, f x ∂μ) ≤ C * μ.real (⋃ j, A j)ᶜ := by
    have hh := setIntegral_mono_on_ae hf.integrableOn (integrable_const C)
      hU.compl hglobal
    simpa only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm] using hh
  rw [← integral_add_compl hU hf, integral_iUnion_fintype hA hdis (fun _ => hf.integrableOn)]
  exact add_le_add (Finset.sum_le_sum fun j _ => hlocalInt j) hbadInt
end MeasureTheory
