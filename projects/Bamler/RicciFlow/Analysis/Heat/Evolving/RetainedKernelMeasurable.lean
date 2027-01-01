/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCorePullback
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-! # Measurable slices of the retained original kernel sequence -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Earlier slices of the actual zero-extended retained kernel are measurable.
This assertion does not require smoothness across the varying core boundary. -/
theorem ClosedKernelCore.measurable_pullbackKernel_earlier
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Measurable (fun y => A.pullbackKernel x t y s) := by
  classical
  by_cases hx : x ∈ A.source
  · have hc : Continuous (fun y : A.source =>
        A.kernel (A.core ⟨x, hx⟩).val t (A.core y).val s) :=
      (A.isKernel.smooth.contMDiffOn.comp_contMDiff
        ((contMDiff_const (c := (t, (A.core ⟨x, hx⟩).val))).prodMk
          ((contMDiff_const (c := s)).prodMk
          (contMDiff_subtype_val.comp A.core.contMDiff)))
        (fun _ => ⟨has, hst, htb⟩)).continuous
    simpa [ClosedKernelCore.pullbackKernel, hx] using
      hc.measurable.dite measurable_const A.source.isOpen.measurableSet
  · simpa only [ClosedKernelCore.pullbackKernel, dite_eq_right hx] using
      (measurable_const : Measurable (fun _ : M => (0 : ℝ)))

/-- Later slices of the same retained kernel are measurable, including at the
final original time. -/
theorem ClosedKernelCore.measurable_pullbackKernel_later
    (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    Measurable (fun x => A.pullbackKernel x t y s) := by
  classical
  by_cases hy : y ∈ A.source
  · have hc : Continuous (fun x : A.source =>
        A.kernel (A.core x).val t (A.core ⟨y, hy⟩).val s) :=
      (A.isKernel.smooth.contMDiffOn.comp_contMDiff
        (((contMDiff_const (c := t)).prodMk (contMDiff_subtype_val.comp A.core.contMDiff)).prodMk
          (contMDiff_const (c := (s, (A.core ⟨y, hy⟩).val)))) (fun _ => ⟨has, hst, htb⟩)).continuous
    simpa [ClosedKernelCore.pullbackKernel, hy] using
      hc.measurable.dite measurable_const A.source.isOpen.measurableSet
  · have hzero : (fun x => A.pullbackKernel x t y s) = fun _ => 0 := by
      funext x
      simp only [ClosedKernelCore.pullbackKernel, dite_eq_right hy]
      split_ifs <;> rfl
    rw [hzero]
    exact measurable_const

end RicciFlow.Analysis.Heat.Evolving
