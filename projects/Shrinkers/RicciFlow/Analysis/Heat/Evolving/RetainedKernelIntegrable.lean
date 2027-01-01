/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelMass

/-! # Actual integrability of both retained original kernel slices -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Finite original earlier mass gives actual integrability of the retained
zero-extended earlier slice, even for a pole outside the core. -/
theorem ClosedKernelCore.integrable_pullbackKernel_earlier
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Integrable (fun y => A.pullbackKernel x t y s) (riemannianVolumeMeasure I M (g s)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (A.measurable_pullbackKernel_earlier has hst htb x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => A.pullbackKernel_nonneg has hst htb x y)).mp
  exact ne_top_of_le_ne_top (by norm_num) (A.lintegral_pullbackKernel_earlier_le_one has hst htb x)

/-- Finite original later mass gives actual integrability of the retained
zero-extended later slice on the original later volume. -/
theorem ClosedKernelCore.integrable_pullbackKernel_later
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    Integrable (fun x => A.pullbackKernel x t y s) (riemannianVolumeMeasure I M (g t)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (A.measurable_pullbackKernel_later has hst htb y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => A.pullbackKernel_nonneg has hst htb x y)).mp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (A.lintegral_pullbackKernel_later_le_exp has hst htb y)

end RicciFlow.Analysis.Heat.Evolving
