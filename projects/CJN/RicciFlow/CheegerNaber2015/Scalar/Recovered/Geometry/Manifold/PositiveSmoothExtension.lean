/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Positive smooth extensions preserving the actual germ near a closed set. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A positive locally smooth scalar has a globally positive smooth extension
of its germ near any closed subset of its domain. -/
theorem exists_positive_contMDiff_eq_near_closed
    {f : M → ℝ} {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hpos : ∀ x ∈ U, 0 < f x) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ (∀ x, 0 < F x) ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  have hlog : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (f x)) U := by
    intro x hx
    exact ((Real.contDiffAt_log.2 (hpos x hx).ne').comp_contMDiffAt
      (x := x) (hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  obtain ⟨F, hF, hFeq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK hU hKU hlog
  refine ⟨fun x => Real.exp (F x), Real.contDiff_exp.comp_contMDiff hF,
    fun x => Real.exp_pos _, ?_⟩
  intro x hx
  filter_upwards [hFeq x hx, hU.mem_nhds (hKU hx)] with y hy hyU
  rw [hy, Real.exp_log (hpos y hyU)]
