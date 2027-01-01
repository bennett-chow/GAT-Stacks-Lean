/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# Exact diagonal potential limits from actual density normalization

The original potential is exactly the negative logarithm of the original
normalized density at positive backward times. A normalized diagonal limit
of one therefore supplies both original diagonal boundary limits.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {M : Type*}

/-- Exact identity between the original potential and normalized density;
no positivity hypothesis on the density is needed for this algebraic identity. -/
theorem terminalPotential_eq_neg_log_normalized
    (n : ℕ) (K : KernelFunction M) (p : M) (T : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : M) :
    terminalPotential n K p T τ y = -Real.log (normalizedTerminalDensity n K p T τ y) := by
  have hb : 0 ≤ 4 * Real.pi * τ := by positivity
  change -Real.log (terminalDensity K p T τ y /
    (4 * Real.pi * τ) ^ (-(n : ℝ) / 2)) =
    -Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * terminalDensity K p T τ y)
  rw [neg_div, Real.rpow_neg hb, div_eq_mul_inv, inv_inv, mul_comm]


/-- A genuine normalized diagonal limit of one implies exactly both
original diagonal potential limits, with their original backward-time filter. -/
theorem diagonalBoundaryLaw_of_normalized
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : KernelFunction M) (a b : ℝ)
    (h : ∀ T ∈ Ioc a b, ∀ p : M,
      Tendsto (fun τ => normalizedTerminalDensity (Module.finrank ℝ E) K p T τ p)
        (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (1 : ℝ))) :
    DiagonalBoundaryLaw (E := E) K a b := by
  intro T hT p
  have hf : Tendsto (fun τ => terminalPotential (Module.finrank ℝ E) K p T τ p)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (0 : ℝ)) := by
    have hh := ((Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp (h T hT p)).neg
    simp only [Real.log_one, neg_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (terminalPotential_eq_neg_log_normalized _ K p T hτ.1 p).symm
  refine ⟨hf, ?_⟩
  have hs : Tendsto Real.sqrt (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (show 𝓝[Ioc (0 : ℝ) (T - a)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [mul_zero] using hs.mul hf

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
