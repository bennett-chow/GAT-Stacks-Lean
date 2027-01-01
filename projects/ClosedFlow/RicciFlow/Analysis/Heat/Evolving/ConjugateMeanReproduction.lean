/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelComposition
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Re-pointed conjugate means and the reproduction formula

For one supplied evolving heat kernel and a continuous test `φ`, the re-pointed mean
`x ↦ ∫ φ dν_{x,t;s}` at a strictly earlier time `s < t` is continuous, and its mean against an
actual conjugate measure `ν_{p,T;t}` is `∫ φ dν_{p,T;s}` (the reproduction formula). Both are
consequences of the kernel contract alone.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Re-pointed conjugate means.** For `a ≤ s < t ≤ T ≤ b` and continuous `φ`, the map
`x ↦ ∫ φ dν_{x,t;s}` is continuous and its `ν_{p,T;t}`-mean is `∫ φ dν_{p,T;s}`. -/
theorem IsEvolvingHeatKernel.continuous_and_integral_conjugate_mean
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t T : ℝ} (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t)
    (htT : t ≤ T) (hTb : T ≤ b) (φ : M → ℝ) (hφ : Continuous φ) (p : M) :
    Continuous (fun x => ∫ z, φ z ∂conjugateKernelMeasure g K t x s) ∧
      (∫ x, (∫ z, φ z ∂conjugateKernelMeasure g K t x s) ∂conjugateKernelMeasure g K T p t) =
        ∫ z, φ z ∂conjugateKernelMeasure g K T p s := by
  have heq (x : M) : (∫ z, φ z ∂conjugateKernelMeasure g K t x s) =
      kernelEvolution g K s φ t x :=
    (hK.kernelEvolution_eq_integral has hst.le (htT.trans hTb) x φ).symm
  refine ⟨?_, ?_⟩
  · have hsm := hK.smoothPositiveTimeData s ⟨has, hst.trans_le (htT.trans hTb)⟩ φ hφ
    exact (continuousOn_univ.mp
      (hsm.continuousOn.uncurry_left t (by exact ⟨hst, htT.trans hTb⟩))).congr fun x => (heq x).symm
  · calc (∫ x, (∫ z, φ z ∂conjugateKernelMeasure g K t x s) ∂conjugateKernelMeasure g K T p t)
        = ∫ x, kernelEvolution g K s φ t x ∂conjugateKernelMeasure g K T p t :=
          integral_congr_ae (Filter.Eventually.of_forall heq)
      _ = kernelEvolution g K s φ T p := hK.integral_kernelEvolution has hst htT hTb φ hφ p
      _ = _ := hK.kernelEvolution_eq_integral has (hst.le.trans htT) hTb p φ

end RicciFlow.Analysis.Heat.Evolving
