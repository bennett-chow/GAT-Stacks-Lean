/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDualForcedIntegral

/-! # Exact transport of smooth signed initial data against the original dual

This is the homogeneous case of the actual dual FTC. In particular it
identifies the initial-face term in the commutator identity with the
forward evolution of the literal initial commutator, without changing K.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth signed initial data evolve by the same original kernel and
pair exactly with its same-pole Doob dual at the initial time. All
regularity and integrability come from the genuine source kernel. -/
theorem closedTangent_doob_dual_heat_seed_pairing
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) {ψ ξ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) :
    (∫ x, kernelEvolution g K c ξ d x*ψ x ∂conjugateKernelMeasure g K T p d) =
      ∫ x, ξ x*closedTangentDoobDualTest g K T p d ψ c x
        ∂conjugateKernelMeasure g K T p c := by
  let U := kernelEvolution g K c ξ
  have hcb : c < b := hcd.trans_le (hdT.le.trans hTb)
  have hs := hK.smoothInitial c ⟨hac,hcb⟩ ξ hξ
  have hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry U) (Icc c d ×ˢ univ) :=
    hs.mono (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have hsol := hK.solvesContinuousData c ⟨hac,hcb⟩ ξ hξ.continuous
  have heq (t : ℝ) (ht : t ∈ Ioo c d) (x : M) :
      HasDerivAt (fun r => U r x) (sliceLaplacian g t (U t) x+0) t := by
    simpa only [add_zero] using hsol.equation t ⟨ht.1,ht.2.trans_le (hdT.le.trans hTb)⟩ x
  have hFTC := closedTangent_doob_dual_forced_integral hK hg hac hcd hdT hTb p hψ U
    (fun _ _ => 0) (hU.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hU.continuousOn
      continuousOn_const heq
  have hz := hFTC.2.2
  have hself : U c = ξ := funext fun x => kernelEvolution_self g K c ξ x
  simp only [zero_mul,integral_zero,intervalIntegral.integral_zero,hself] at hz
  exact sub_eq_zero.mp hz

end RicciFlow.VolumeDichotomy
