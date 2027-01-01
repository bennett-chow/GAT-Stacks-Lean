/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Compactness.EventuallyBounded

/-! # One smooth nonnegative subsequence from actual local jet bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Eventual local bounds on every actual derivative of a nonnegative smooth
sequence give one subsequence and one nonnegative smooth limit on the whole
open domain. The same subsequence serves every derivative order and compact
subset. This open-domain engine does not assert closed-time endpoint convergence. -/
theorem exists_nonnegative_smooth_subsequence
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → ℝ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hbound : ∀ k : ℕ, ∀ K : Set E, IsCompact K → K ⊆ U →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C)
    (hpos : ∀ i, ∀ x ∈ U, 0 ≤ f i x) :
    ∃ (φ : ℕ → ℕ) (g : E → ℝ), StrictMono φ ∧ ContDiffOn ℝ ∞ g U ∧
      MapCInfConvergenceOnCompacts U (fun i => f (φ i)) g ∧ ∀ x ∈ U, 0 ≤ g x := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := exists_cInf_subseq_on_of_eventually_bdd hU f hf hbound
  refine ⟨φ, g, hφ, hg, hconv, ?_⟩
  intro x hx
  have hpoint := (tendstoUniformlyOn_of_cPConvergence
    (hconv {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0)).tendsto_at
      (mem_singleton x)
  exact ge_of_tendsto hpoint (Eventually.of_forall (fun i => hpos (φ i) x hx))

end RicciFlow.Analysis.Calculus.Compactness
