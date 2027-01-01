/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.HarnackGapUnscaling
import RicciFlow.Pseudolocality.Kernel.RescaledDensityInputs
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Entropy.SlicePerelmanScaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Unscale the same negative density integral and backward-time ball -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Geometry.Integration
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Kernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Heat.Evolving

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Every positive-time slice of the same supplied smooth kernel is smooth,
including the original earlier endpoint. -/
theorem terminalDensity_contMDiff {K : KernelFunction M} {a b T t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hT : T ≤ b)
    (ht : t ∈ Ioc 0 (T - a)) (p : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T t) := by
  apply contMDiffOn_univ.mp
  exact (terminalDensity_contMDiffOn hK hT p).comp
    ((contMDiffOn_const (c := t)).prodMk contMDiffOn_id)
    (fun _ _ => ⟨ht, mem_univ _⟩)

/-- The same given original kernel supplies all regularity and positivity for
exact Harnack sign and ball-integral transport. The rescaled expression is not
replaced by a separately selected kernel. -/
theorem supplied_rescaled_kernel_sign_and_ball_integral
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {a T c t : ℝ} (hK : IsEvolvingHeatKernel g a T K)
    (hc : 0 < c) (ht : 0 < t) (hwindow : t / c ≤ T - a) (p : M)
    (hV : ∀ x, slicePerelmanV (g (T - t / c)) (terminalDensity K p T (t / c)) (t / c) x ≤ 0) :
    (∀ x, slicePerelmanV (rescaledMetricFamily g c hc T (-t))
      (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 t) t x ≤ 0) ∧
    (∫ x in riemannianBallOf (rescaledMetricFamily g c hc T (-t)) p (Real.sqrt t),
      slicePerelmanV (rescaledMetricFamily g c hc T (-t))
        (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 t) t x
        ∂riemannianVolumeMeasure I M (rescaledMetricFamily g c hc T (-t))) =
      ∫ x in riemannianBallOf (g (T - t / c)) p (Real.sqrt (t / c)),
        slicePerelmanV (g (T - t / c)) (terminalDensity K p T (t / c)) (t / c) x
          ∂riemannianVolumeMeasure I M (g (T - t / c)) := by
  have hτ : t / c ∈ Ioc 0 (T - a) := ⟨div_pos ht hc, hwindow⟩
  have hu := terminalDensity_contMDiff hK.smooth le_rfl hτ p
  have hpos := terminalDensity_pos hK le_rfl hτ p
  refine ⟨?_, Rigidity.rescaled_kernel_harnack_ball_integral_eq_original g K hc ht T p hu hpos⟩
  intro x
  rw [slicePerelmanV_rescaled_kernel g K hc ht T p x hu hpos]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hc _).le (hV x)

end RicciFlow.Pseudolocality.Kernel
