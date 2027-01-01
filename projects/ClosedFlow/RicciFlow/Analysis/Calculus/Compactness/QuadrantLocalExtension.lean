/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Quadrant

/-! # Genuine local extensions across two closed time faces -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth function on a quadrant intersected with an open set has a genuine
smooth extension near any of its points. Both closed faces are retained. -/
theorem exists_contDiff_extension_quadrant_nhdsWithin
    {f : ℝ × (ℝ × E) → F} {a b : ℝ} {U : Set (ℝ × (ℝ × E))}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (Ici b ×ˢ univ)) ∩ U))
    (hU : IsOpen U) {x : ℝ × (ℝ × E)} (hx : x ∈ U) :
    ∃ G : ℝ × (ℝ × E) → F, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝[Ici a ×ˢ (Ici b ×ˢ univ)] x] f := by
  obtain ⟨g, hg, -, hgeq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_cutoff_extension hU hf hx
  obtain ⟨G, hG, hGg⟩ := hg.exists_contDiff_extension_quadrant
  refine ⟨G, hG, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hgeq.filter_mono nhdsWithin_le_nhds] with y hy hyeq
  exact (hGg hy).trans hyeq

end RicciFlow.Analysis.Calculus
