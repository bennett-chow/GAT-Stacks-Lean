/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.ParameterizedMovingSetIntegral
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Actual kernel set integrals on separated closed time windows -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier-variable set mass is jointly continuous in both times and the
later point on separated original closed windows. The earlier set is merely
measurable and the measure is its actual evolving Riemannian volume. -/
theorem continuousOn_kernel_earlier_set_mass
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d e f : ℝ} {K : KernelFunction M}
    (hkernel : KernelSmoothOn (I := I) K a b) (hg : LocallySmoothOn g (Icc a b))
    (hae : a ≤ e) (hfc : f < c) (hdb : d ≤ b) {A : Set M} (hA : MeasurableSet A) :
    ContinuousOn (fun z : (ℝ × ℝ) × M =>
      ∫ y in A, K z.2 z.1.1 y z.1.2 ∂sliceVolume g z.1.2)
      ((Icc c d ×ˢ Icc e f) ×ˢ univ) := by
  refine continuousOn_parameterized_setIntegral_moving_volume hg (g a)
    ((continuous_snd.comp continuous_fst).continuousOn) ?_ hA ?_
  · intro z hz
    exact ⟨le_trans hae hz.1.2.1, le_trans hz.1.2.2
      (le_trans hfc.le (le_trans hz.1.1.1 (le_trans hz.1.1.2 hdb)))⟩
  · apply hkernel.contMDiffOn.continuousOn.comp
      (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd)).continuousOn
    intro z hz
    exact ⟨le_trans hae hz.1.1.2.1,
      lt_of_le_of_lt hz.1.1.2.2 (lt_of_lt_of_le hfc hz.1.1.1.1),
      le_trans hz.1.1.1.2 hdb⟩

/-- The actual two-set kernel pairing is continuous jointly in its two times
on separated closed windows, including the original initial and final faces. -/
theorem continuousOn_kernel_two_set_pairing
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d e f : ℝ} {K : KernelFunction M}
    (hkernel : KernelSmoothOn (I := I) K a b) (hg : LocallySmoothOn g (Icc a b))
    (hae : a ≤ e) (hfc : f < c) (hdb : d ≤ b)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ContinuousOn (fun z : ℝ × ℝ =>
      ∫ x in B, ∫ y in A, K x z.1 y z.2 ∂sliceVolume g z.2 ∂sliceVolume g z.1)
      (Icc c d ×ˢ Icc e f) := by
  apply continuousOn_parameterized_setIntegral_moving_volume hg (g a)
    continuous_fst.continuousOn _ hB
    (continuousOn_kernel_earlier_set_mass hkernel hg hae hfc hdb hA)
  intro z hz
  exact ⟨le_trans hae (le_trans hz.2.1
    (le_trans hz.2.2 (le_trans hfc.le hz.1.1))), le_trans hz.1.2 hdb⟩

end RicciFlow.Analysis.Heat.Evolving
