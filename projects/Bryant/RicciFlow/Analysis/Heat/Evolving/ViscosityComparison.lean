/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ViscosityComparison
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-!
# Conditional comparison of continuous viscosity subsolutions with the same kernel

No differentiability of the subsolution or terminal derivatives of the heat
solution are required. Kernel existence remains a separate workstream.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem viscosity_subsolution_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ))
    (hvisc : IsViscosityHeatSubsolutionOn g u s t)
    (φ : M → ℝ) (hφ : Continuous φ) (hinit : ∀ y, u s y ≤ φ y) :
    ∀ r ∈ Icc s t, ∀ y, u r y ≤ kernelEvolution g K s φ r y := by
  have hv := hK.solvesContinuousData s ⟨has,hst.trans_le htb⟩ φ hφ
  apply compact_viscosity_heat_comparison g hu
    (hv.continuous.mono (fun z hz => ⟨⟨hz.1.1,hz.1.2.trans htb⟩,hz.2⟩)) hvisc
    (fun r hr y => (hv.equation r ⟨hr.1,hr.2.trans_le htb⟩ y).differentiableAt)
    (fun r hr => hv.spatialC2 r ⟨hr.1,hr.2.trans_le htb⟩)
  · intro r hr y
    unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
    rw [(hv.equation r ⟨hr.1,hr.2.trans_le htb⟩ y).deriv]
    simp only [sliceLaplacian, sub_self, le_refl]
  · simpa only [kernelEvolution_self] using hinit

/-- A continuous viscosity subsolution is bounded by expectation of its own
initial value under the same supplied conjugate kernel, including final time. -/
theorem viscosity_subsolution_le_conjugate_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc s t ×ˢ univ))
    (hvisc : IsViscosityHeatSubsolutionOn g u s t) (x : M) :
    u t x ≤ ∫ y, u s y ∂conjugateKernelMeasure g K t x s := by
  have hφ : Continuous (u s) := by
    rw [← continuousOn_univ]
    exact hu.comp (f := fun y : M => (s, y)) (by fun_prop)
      (fun y _ => ⟨⟨le_rfl,hst.le⟩,mem_univ y⟩)
  have h := viscosity_subsolution_le_kernelEvolution hK has hst htb u hu hvisc
    (u s) hφ (fun _ => le_rfl) t ⟨hst.le,le_rfl⟩ x
  rwa [hK.kernelEvolution_eq_integral has hst.le htb] at h
end RicciFlow.Analysis.Heat.Evolving
