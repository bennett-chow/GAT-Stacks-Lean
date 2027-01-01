/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# Exact normalization of the finite remainder

Multiplying the actual finite remainder by the heat normalization gives an
integer power of the backward time, with its exact supplied coefficient.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The exact signed remainder implies a uniform normalized density error
of order N+1. The original coefficient is retained algebraically. -/
theorem FiniteRemainderLaw.normalized_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M}
    {a b : ℝ} {N : ℕ} {A h₀ : ℝ} (hR : FiniteRemainderLaw g K P a b N A h₀)
    {T τ : ℝ} (hT : T ∈ Ioc a b) (hτ : τ ∈ Ioc (0 : ℝ) (min h₀ (T - a)))
    (p y : M) :
    |normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y -
      normalizedTerminalDensity (Module.finrank ℝ E) P p T τ y| ≤
      ((4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (A / ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2))) * τ ^ (N + 1) := by
  have hgap : T - (T - τ) = τ := sub_sub_cancel T τ
  have hs : a ≤ T - τ := by linarith [(le_min_iff.mp hτ.2).2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hb := (hR (T - τ) T hs hst hT.2
    (by simpa only [hgap] using (le_min_iff.mp hτ.2).1) p y).2.2.2
  rw [hgap] at hb
  have hτ0 : 0 < τ := hτ.1
  have hc : 0 < (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have he : (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (A / ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
        τ ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2)) =
      ((4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (A / ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2))) * τ ^ (N + 1) := by
    rw [Real.mul_rpow (by positivity) hτ.1.le]
    calc
      _ = ((4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (A / ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2))) *
          (τ ^ ((Module.finrank ℝ E : ℝ) / 2) *
            τ ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hτ.1,
          show (Module.finrank ℝ E : ℝ) / 2 +
            ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) = ((N + 1 : ℕ) : ℝ) by
              push_cast; ring,
          Real.rpow_natCast]
  unfold normalizedTerminalDensity terminalDensity
  rw [← mul_sub, abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hb hc.le).trans_eq he

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
