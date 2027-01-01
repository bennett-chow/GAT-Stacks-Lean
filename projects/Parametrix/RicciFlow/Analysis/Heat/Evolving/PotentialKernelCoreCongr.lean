/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCoreCongr

/-!
# Locality of the actual potential kernel in its original coefficients

Equality of metric and potential on the original closed slab transports every
classical field. No off-slab coefficient agreement is required.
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

/-- Exact metric and potential agreement on the original closed slab transports the
classical potential kernel core, including the original solution class and trace. -/
theorem IsClassicalPotentialKernelCore.congr_coefficients
    {g g' : ℝ → SmoothRiemannianMetric I M} {Q Q' : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K) (he : EqOn g' g (Icc a b))
    (hQ : EqOn Q' Q (Icc a b)) :
    IsClassicalPotentialKernelCore g' Q' a b K := by
  have hsolution : ∀ {s : ℝ}, a ≤ s → ∀ {φ u},
      IsPotentialHeatSolution g Q s b φ u → IsPotentialHeatSolution g' Q' s b φ u := by
    intro s has φ u hu
    exact hu.congr_coefficients
      (fun r hr => he ⟨has.trans hr.1, hr.2⟩) (fun r hr => hQ ⟨has.trans hr.1, hr.2⟩)
  refine ⟨hK.continuousPoles, hK.spatialSmooth, hK.nonnegative, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t has hst htb x y
    simpa only [he ⟨has.trans hst.le, htb⟩, hQ ⟨has.trans hst.le, htb⟩] using
      hK.forward s t has hst htb x y
  · intro s t has hst htb x φ hφ
    simpa only [sliceVolume, he ⟨has, hst.le.trans htb⟩] using
      hK.integrableEarlier s t has hst htb x φ hφ
  · intro s t has hst htb y φ hφ
    simpa only [sliceVolume, he ⟨has.trans hst.le, htb⟩] using
      hK.integrableLater s t has hst htb y φ hφ
  · intro s r t has hsr hrt htb x y
    simpa only [sliceVolume, he ⟨has.trans hsr.le, hrt.le.trans htb⟩] using
      hK.composition s r t has hsr hrt htb x y
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hsolution hs.1 (hK.solvesContinuousData s hs φ hφ)
  · intro s hs φ hφ u hu
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    apply hK.uniqueContinuousData s hs φ hφ u
    exact hu.congr_coefficients
      (fun r hr => (he ⟨hs.1.trans hr.1, hr.2⟩).symm)
      (fun r hr => (hQ ⟨hs.1.trans hr.1, hr.2⟩).symm)
  · intro s hs φ hφ
    rw [kernelEvolution_congr_metric (he ⟨hs.1, hs.2.le⟩)]
    exact hK.uniformInitial s hs φ hφ

end RicciFlow.Analysis.Heat.Evolving
