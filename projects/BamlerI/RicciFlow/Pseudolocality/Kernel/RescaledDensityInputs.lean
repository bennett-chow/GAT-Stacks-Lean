/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanScaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import Mathlib.Topology.Order.Basic

/-! # The same explicitly rescaled kernel retains its terminal and sign inputs -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Kernel
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Entropy

/-- The individual square-root terminal-potential boundary is preserved by
any fixed positive parabolic rescaling of exactly the same kernel expression.
No uniform rate in a sequence of kernels is asserted. -/
theorem terminal_sqrt_potential_tendsto_rescaled {M : Type*} (n : ℕ)
    (K : KernelFunction M) (p : M) {c : ℝ} (hc : 0 < c) (T : ℝ)
    (hzero : Tendsto (fun t => Real.sqrt t * terminalPotential n K p T t p)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => Real.sqrt t *
      terminalPotential n (rescaledKernel n K c T) p 0 t p) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ => t / c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using ht.div_const c
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hc
  have hh := (hzero.comp hdiv).const_mul (Real.sqrt c)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hp := terminalPotential_rescaledKernel n K hc (div_pos ht0 hc) T T p p
  simp only [sub_self, mul_zero, mul_div_cancel₀ _ hc.ne'] at hp
  simp only [Function.comp_def]
  rw [hp, ← mul_assoc]
  congr 1
  rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual Harnack density scaling for exactly the rescaled original kernel.
This identity transports nonpositivity without replacing the kernel. -/
theorem slicePerelmanV_rescaled_kernel
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (T : ℝ) (p x : M)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T (t / c)))
    (hpos : ∀ y, 0 < terminalDensity K p T (t / c) y) :
    slicePerelmanV (rescaledMetricFamily g c hc T (-t))
      (terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 t) t x =
        c ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          slicePerelmanV (g (T - t / c)) (terminalDensity K p T (t / c)) (t / c) x := by
  have heq : terminalDensity (rescaledKernel (Module.finrank ℝ E) K c T) p 0 t =
      fun y => c ^ (-(Module.finrank ℝ E : ℝ) / 2) * terminalDensity K p T (t / c) y := by
    funext y
    have hh := terminalDensity_rescaledKernel (Module.finrank ℝ E) K hc T T (t / c) p y
    simpa only [sub_self, mul_zero, mul_div_cancel₀ _ hc.ne'] using hh
  rw [heq]
  have hh := slicePerelmanV_scaled_density (g (T - t / c)) hu hpos hc (div_pos ht hc) x
  simpa only [rescaledMetricFamily, show T + -t / c = T - t / c by ring,
    mul_div_cancel₀ _ hc.ne'] using hh

end RicciFlow.Pseudolocality.Kernel
