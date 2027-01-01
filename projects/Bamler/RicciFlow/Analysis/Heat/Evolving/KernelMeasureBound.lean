/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import Mathlib.Tactic.Linarith

/-! # Finite density domination for an actual supplied conjugate kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [I.Boundaryless] in
/-- At every positive gap an actual compact conjugate kernel has a finite positive density bound. -/
theorem IsEvolvingHeatKernel.exists_conjugate_measure_le_smul_volume
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    ∃ B : ℝ, 0 < B ∧ conjugateKernelMeasure g K t x s ≤
      ENNReal.ofReal B • riemannianVolumeMeasure I M (g s) := by
  have hk : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hk.continuousOn
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  rw [conjugateKernelMeasure_of_lt g K hst]
  change (sliceVolume g s).withDensity _ ≤ ENNReal.ofReal (max B 0 + 1) • sliceVolume g s
  rw [← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall (fun y => ENNReal.ofReal_le_ofReal
    ((hB (mem_image_of_mem _ (mem_univ y))).trans (by linarith [le_max_left B 0])))
end
end RicciFlow.Analysis.Heat.Evolving
