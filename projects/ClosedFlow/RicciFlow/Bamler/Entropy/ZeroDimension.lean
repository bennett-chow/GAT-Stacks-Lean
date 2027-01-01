/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelZeroDimension
import RicciFlow.Bamler.Entropy.NashBasepoint

/-!
# Potential and Nash entropy in dimension zero

For a supplied full evolving heat kernel, the actual logarithmic potential
and pointed Nash entropy vanish at admitted strict time pairs. This does not
assert kernel existence or prescribe potential or entropy at equal time.
-/

set_option autoImplicit false
noncomputable section

open Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual original kernel potential vanishes at every admitted strict pair. -/
theorem kernelPotential_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    kernelPotential g K s t x y = 0 := by
  simp only [kernelPotential, hK.eq_one_of_finrank_eq_zero_of_compactSpace hn has hst htb,
    Real.log_one, neg_zero, hn, Nat.cast_zero, zero_div, zero_mul, sub_zero]

/-- The actual original pointed Nash entropy vanishes at every admitted strict pair. -/
theorem pointedNashEntropy_eq_zero_of_finrank_eq_zero_of_compactSpace
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    pointedNashEntropy g K s t x = 0 := by
  simp only [pointedNashEntropy, hK.eq_one_of_finrank_eq_zero_of_compactSpace hn has hst htb,
    Real.log_one, mul_zero, integral_zero, neg_zero, hn, Nat.cast_zero,
    zero_div, zero_mul, sub_zero]

end RicciFlow.Bamler.Entropy
