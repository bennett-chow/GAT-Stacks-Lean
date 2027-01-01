/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ZeroDimensional
import RicciFlow.Bamler.Entropy.Nash

/-!
# Original-reference Nash entropy in dimension zero

Actual Riemannian volume and the mass normalization of the same supplied
kernel give density one. The original pointed Nash entropy is therefore
zero at every admitted positive time gap, on a closed slab or an arbitrary
original time set. No positive-dimensional small-time theorem is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- The original Nash entropy of any supplied actual full kernel is zero
in dimension zero, including both outer faces of its closed slab. -/
theorem pointedNashEntropy_eq_zero_of_finrank_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hn : Module.finrank ℝ E = 0)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    pointedNashEntropy g K s t x = 0 := by
  have hvalue (y : M) : K x t y s = 1 :=
    hK.eq_one_of_finrank_eq_zero hn has hst htb x y
  simp only [pointedNashEntropy, hvalue, Real.log_one, mul_zero, integral_zero,
    hn, Nat.cast_zero, zero_div, zero_mul, neg_zero, sub_zero]

/-- The original-reference zero-dimensional identity uses the same kernel
on the original time set; no extension or interval connectedness is required. -/
theorem pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ} {s t : ℝ}
    (hK : IsEvolvingHeatKernelOn g J K) (hn : Module.finrank ℝ E = 0)
    (hst : s < t) (hwindow : Icc s t ⊆ J) (x : M) :
    pointedNashEntropy g K s t x = 0 :=
  pointedNashEntropy_eq_zero_of_finrank_eq_zero (hK s t hst hwindow) hn
    le_rfl hst le_rfl x

end RicciFlow.Bamler.Entropy
