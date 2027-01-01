/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelDuality
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelFull
import RicciFlow.Analysis.IntegralKernel.ContinuousDuality

/-!
# Actual potential-kernel transpose identity for arbitrary time reversal

The two genuine Riemannian measures, compact Fubini and continuous pairing
separation turn evolution duality into equality of the original densities.
The reverse kernel is constructed from the exact reverse-adjoint coefficients.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pointwise transpose identity for the actual forward and reverse-adjoint
kernels about any real constant, through both original outer time faces. -/
theorem IsEvolvingPotentialKernel.reverse_adjoint_reciprocity
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c s t : ℝ}
    {K L : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hL : IsEvolvingPotentialKernel (fun r => g (c - r))
      (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x) (c - b) (c - a) L)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    K x t y s = L y (c - s) x (c - t) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := sliceVolume g s
  let ν := sliceVolume g t
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g t)
  have hcs : c - s ≤ c - a := by linarith
  have hct : c - b ≤ c - t := by linarith
  have hcts : c - t < c - s := by linarith
  apply kernel_eq_of_continuous_dual_actions μ ν
    (fun p => K p.2 t p.1 s) (fun p => L p.2 (c - s) p.1 (c - t))
    (hK.continuousPoles s t has hst htb)
    (hL.continuousPoles (c - t) (c - s) hct hcts hcs) ?_ y x
  intro φ ψ hφ hψ
  have h := hK.reverse_adjoint_duality hL hg hQ has hst htb φ ψ hφ hψ
  simpa only [kernelEvolution, ite_eq_right hst.ne', ite_eq_right hcts.ne',
    sliceVolume, show c - (c - t) = t by ring] using! h

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The exact reverse-adjoint kernel is a constructed full potential kernel,
and its actual density is the transpose of the supplied original kernel.
Neither its existence nor its normalization is an extra assumption. -/
theorem exists_reverse_adjoint_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b) (c : ℝ) :
    ∃ L : KernelFunction M,
      IsEvolvingPotentialKernel (fun r => g (c - r))
        (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x) (c - b) (c - a) L ∧
      ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, K x t y s = L y (c - s) x (c - t) := by
  obtain ⟨L, hL, _⟩ := exists_unique_evolving_potential_kernel (c - b) (c - a)
    (by linarith) (fun r => g (c - r)) (hg.reverse c)
      (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x)
      (potentialLocallySmoothOn_reverse_adjoint hab hg hQ c)
  exact ⟨L, hL, fun _ _ has hst htb x y =>
    hK.reverse_adjoint_reciprocity hL hg hQ has hst htb x y⟩

end RicciFlow.Analysis.Heat.Evolving
