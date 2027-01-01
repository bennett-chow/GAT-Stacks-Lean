/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite combinations of L1 errors on varying sources

Fixed scalar combinations preserve vanishing integral norms even when the
underlying measure spaces vary. Integrability is required before the real
integrals are used as L1 budgets.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory
/-- A finite linear combination has an L1 bound by the coefficient-weighted L1 norms. -/
theorem integral_norm_finset_smul_le
    {A S F : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset A) (c : A → ℝ) {f : A → S → F}
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    (∫ x, ‖∑ a ∈ s, c a • f a x‖ ∂μ) ≤
      ∑ a ∈ s, |c a| * (∫ x, ‖f a x‖ ∂μ) := by
  have hi := integrable_finsetSum s (fun a ha => (hf a ha).smul (c a))
  have hn := integrable_finsetSum s (fun a ha => ((hf a ha).smul (c a)).norm)
  calc
    _ ≤ ∫ x, ∑ a ∈ s, ‖c a • f a x‖ ∂μ :=
      integral_mono hi.norm hn (fun x => norm_sum_le s _)
    _ = ∑ a ∈ s, ∫ x, ‖c a • f a x‖ ∂μ :=
      integral_finsetSum s (fun a ha => ((hf a ha).smul (c a)).norm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [norm_smul, Real.norm_eq_abs, integral_const_mul]

/-- Fixed finite linear combinations preserve vanishing L1 error on varying measure spaces. -/
theorem tendsto_integral_norm_finset_smul
    {A J F : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter J} (s : Finset A) (c : A → ℝ) {f : (i : J) → A → Ω i → F}
    (hf : ∀ i a, a ∈ s → Integrable (f i a) (μ i))
    (hlim : ∀ a ∈ s, Tendsto (fun i => ∫ x, ‖f i a x‖ ∂μ i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖∑ a ∈ s, c a • f i a x‖ ∂μ i) l (𝓝 0) := by
  have hb : Tendsto (fun i => ∑ a ∈ s, |c a| * (∫ x, ‖f i a x‖ ∂μ i))
      l (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun a ha => (hlim a ha).const_mul |c a|)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · intro i
    exact integral_nonneg (fun x => norm_nonneg _)
  · intro i
    exact integral_norm_finset_smul_le s c (hf i)
end MeasureTheory

