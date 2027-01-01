/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore

/-!
# The original fixed-pole kernel as an actual later evolution

Composition identifies a positive-time fixed-pole slice with its genuine
continuous-data evolution. This gives joint continuity on every closed
interval separated from the original pole time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Evolving an actual positive-time fixed-pole slice recovers the same
original kernel at every later time, including the new initial slice itself. -/
theorem IsClassicalHeatKernelCore.evolution_fixed_pole
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) {s r t : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htz : t ≤ z) (y x : M) :
    kernelEvolution g K r (fun v => K v r y s) t x = K x t y s := by
  rcases hrt.eq_or_lt with he | he
  · subst t
    exact kernelEvolution_self g K r (fun v => K v r y s) x
  · rw [kernelEvolution, ite_eq_right he.ne']
    exact (hK.composition s r t has hsr he htz x y).symm

/-- The original fixed-pole kernel is jointly continuous through any original
closed time interval at strictly positive distance from its pole time. -/
theorem IsClassicalHeatKernelCore.continuous_fixed_pole
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a z K) {s r t : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htz : t ≤ z) (y : M) :
    ContinuousOn (fun p : ℝ × M => K p.2 p.1 y s) (Icc r t ×ˢ univ) := by
  have hφ : Continuous (fun v => K v r y s) :=
    (hK.spatialSmooth s r has hsr (hrt.le.trans htz) y).continuous
  have hu := hK.solvesContinuousData r ⟨has.trans hsr.le, hrt.trans_le htz⟩ _ hφ
  apply (hu.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl htz) Subset.rfl)).congr
  intro p hp
  exact (hK.evolution_fixed_pole has hsr hp.1.1 (hp.1.2.trans htz) y p.2).symm

end RicciFlow.Analysis.Heat.Evolving
