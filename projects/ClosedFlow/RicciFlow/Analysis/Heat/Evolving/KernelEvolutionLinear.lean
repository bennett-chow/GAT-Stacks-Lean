/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-!
# Additivity of canonical evolving heat-kernel evolution

The same conjugate probability measure represents all three evolutions, including
its equal-time Dirac case. Compactness makes continuous data integrable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Evolution by one supplied kernel preserves sums of continuous initial data. -/
theorem kernelEvolution_add
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ ψ : M → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (x : M) :
    kernelEvolution g K s (fun y => φ y + ψ y) t x =
      kernelEvolution g K s φ t x + kernelEvolution g K s ψ t x := by
  let := hK.isProbabilityMeasure_conjugate has hst htb x
  have hiφ : Integrable φ (conjugateKernelMeasure g K t x s) :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiψ : Integrable ψ (conjugateKernelMeasure g K t x s) :=
    hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hK.kernelEvolution_eq_integral has hst htb x,
    hK.kernelEvolution_eq_integral has hst htb x,
    hK.kernelEvolution_eq_integral has hst htb x]
  exact integral_add hiφ hiψ

end RicciFlow.Analysis.Heat.Evolving
