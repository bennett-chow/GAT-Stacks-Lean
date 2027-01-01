/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore

/-!
# The proved classical core of the original heat-kernel endpoint

This records exactly the currently constructed classical fields in the original
kernel interface. It is not the full IsEvolvingHeatKernel contract: joint
spacetime smoothness, strict positivity, adjoint laws, smooth initial data and
the two weak diagonal laws are deliberately not asserted here.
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

/-- The original evolution depends on the metric only through the earlier
slice volume. Agreement at that slice gives equality for every later argument. -/
theorem kernelEvolution_congr_metric
    {g g' : ℝ → SmoothRiemannianMetric I M} {s : ℝ} (he : g' s = g s)
    (K : KernelFunction M) (φ : M → ℝ) :
    kernelEvolution g' K s φ = kernelEvolution g K s φ := by
  funext t x
  simp only [kernelEvolution, sliceVolume, he]

/-- Exact metric agreement on the original closed slab transports the
classical kernel core, including the original solution class and trace. -/
theorem IsClassicalHeatKernelCore.congr_metric
    {g g' : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (he : EqOn g' g (Icc a b)) :
    IsClassicalHeatKernelCore g' a b K := by
  have hsolution : ∀ {s : ℝ}, a ≤ s → ∀ {φ u},
      IsHeatSolution g s b φ u → IsHeatSolution g' s b φ u := by
    intro s has φ u hu
    apply (isHeatSolution_iff_potential_zero g' s b φ u).mpr
    exact ((isHeatSolution_iff_potential_zero g s b φ u).mp hu).congr_coefficients
      (fun r hr => he ⟨has.trans hr.1, hr.2⟩) (fun _ _ => rfl)
  refine ⟨hK.continuousPoles, hK.spatialSmooth, hK.nonnegative, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    simpa only [sliceLaplacian, he ⟨has.trans hst.le, htb⟩] using hK.forward s t has hst htb x y
  · intro s t has hst htb x φ hφ
    simpa only [sliceVolume, he ⟨has, hst.le.trans htb⟩] using
      hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    simpa only [sliceVolume, he ⟨has.trans hst.le, htb⟩] using
      hK.integrableLater s t has hst htb y φ hφ
  · intro s t has hst htb x
    simpa only [sliceVolume, he ⟨has, hst.le.trans htb⟩] using hK.mass s t has hst htb x
  · intro s r t has hsr hrt htb x y
    simpa only [sliceVolume, he ⟨has.trans hsr.le, hrt.le.trans htb⟩] using
      hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hsolution hs.1 (hK.solvesContinuousData s hs φ hφ)
  · intro s hs φ hφ u hu
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    apply hK.uniqueContinuousData s hs φ hφ u
    apply (isHeatSolution_iff_potential_zero g s b φ u).mpr
    exact ((isHeatSolution_iff_potential_zero g' s b φ u).mp hu).congr_coefficients
      (fun r hr => (he ⟨hs.1.trans hr.1, hr.2⟩).symm) (fun _ _ => rfl)
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hK.uniformInitial s hs φ hφ

end RicciFlow.Analysis.Heat.Evolving
