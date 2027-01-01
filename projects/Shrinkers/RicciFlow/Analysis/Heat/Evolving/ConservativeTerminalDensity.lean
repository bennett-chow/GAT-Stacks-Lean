/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConservativeAdjointKernel

/-! # Actual terminal-density consumers of conservative adjoint laws -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strict positivity of the same terminal density including the oldest face. -/
theorem IsConservativeAdjointKernel.terminalDensity_pos
    {g : ℝ → SmoothRiemannianMetric I M} {a b T τ : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K) (hT : T ≤ b)
    (hτ : τ ∈ Ioc 0 (T - a)) (p x : M) : 0 < terminalDensity K p T τ x :=
  hK.positive (T - τ) T (by linarith [hτ.2]) (by linarith [hτ.1]) hT p x

/-- Genuine unit mass, expressed as a nonnegative extended integral. -/
theorem IsConservativeAdjointKernel.lintegral_terminalDensity_eq_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b T τ : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K) (hT : T ≤ b)
    (hτ : τ ∈ Ioc 0 (T - a)) (p : M) :
    (∫⁻ x, ENNReal.ofReal (terminalDensity K p T τ x)
      ∂riemannianVolumeMeasure I M (g (T - τ))) = 1 := by
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hi := hK.integrableEarlier (T - τ) T has hst hT p
  change (∫⁻ x, ENNReal.ofReal (K p T x (T - τ))
    ∂riemannianVolumeMeasure I M (g (T - τ))) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (hK.positive _ _ has hst hT p x).le)]
  rw [hK.mass _ _ has hst hT p, ENNReal.ofReal_one]

/-- The actual backward conjugate equation on the positive interior interval. -/
theorem IsConservativeAdjointKernel.terminalDensity_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {a b T τ : ℝ} {K : KernelFunction M}
    (hK : IsConservativeAdjointKernel g a b K) (hT : T ≤ b)
    (hτ : τ ∈ Ioo 0 (T - a)) (p x : M) :
    HasDerivAt (fun r => terminalDensity K p T r x)
      (laplacian (LeviCivita (g (T - τ))) (g (T - τ)) (terminalDensity K p T τ) x -
        metricScalarAt (g (T - τ)) x * terminalDensity K p T τ x) τ := by
  have has : a < T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hd := (hK.adjoint (T - τ) T has hst hT p x).comp_const_sub T τ
  change HasDerivAt (fun r => K p T x (T - r))
    (laplacian (LeviCivita (g (T - τ))) (g (T - τ)) (fun y => K p T y (T - τ)) x -
      metricScalarAt (g (T - τ)) x * K p T x (T - τ)) τ
  convert hd using 1; ring

end RicciFlow.Analysis.Heat.Evolving
