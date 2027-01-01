/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Convolution.C1Approximation
import RicciFlow.Analysis.Calculus.CompactLocalExtension

/-! # Smooth C1 approximation on compact subsets of an open domain

The arbitrary values outside the open domain do not enter the construction.
A compact extension agrees near the prescribed compact set, so both the value
and the actual first derivative of that extension agree there before mollifying.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A C1 map on an open set can be approximated on a compact subset by a
global smooth compactly supported map, with uniform actual derivative control. -/
theorem ContDiffOn.exists_contDiff_C1_approx_on_compact
    {f : E → F} {U K : Set E} (hf : ContDiffOn ℝ 1 f U)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε := by
  obtain ⟨h, hh, hc, _, heq⟩ := hf.exists_compactSupport_extension_near hU hK hKU
  obtain ⟨g, hg, hgc, hv, hd⟩ := hc.exists_contDiff_C1_approx hh hε
  refine ⟨g, hg, hgc, ?_⟩
  intro x hx
  have he := heq x hx
  constructor
  · simpa only [he.eq_of_nhds] using hv x
  · simpa only [he.fderiv_eq] using hd x
