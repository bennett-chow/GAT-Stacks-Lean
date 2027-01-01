/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ZeroDimension
import RicciFlow.Bamler.Entropy.ZeroDimension
import RicciFlow.Bamler.Entropy.PointedSolitonDefect
import RicciFlow.Bamler.Entropy.PointedDissipation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero

/-!
# Actual entropy and dissipation in dimension zero

Positive-rank tensor norms vanish algebraically for arbitrary total data.
The W identity instead retains the full kernel and its genuine positive gap.
-/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff

open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic rank-two soliton defect vanishes in dimension zero,
including arbitrary total-definition times and densities. -/
theorem kernelSolitonDefectSq_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s T : ℝ) (p x : M) :
    kernelSolitonDefectSq g K s T p x = 0 := by
  by_contra h
  exact finrank_ne_zero_of_normSq0S_ne_zero (g s) x (by decide : 0 < 2) _ h hn

variable [T2Space M] [CompactSpace M]

/-- The actual dissipation integral vanishes in dimension zero for any
original density and scale, with no kernel or positivity hypothesis. -/
theorem pointedDissipation_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0) (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T : ℝ) (x : M) (τ : ℝ) :
    pointedDissipation g K T x τ = 0 := by
  have hz (y : M) (A : Tensor0SSpace 2 I y) : normSq0S (g (T - τ)) y 2 A = 0 := by
    by_contra h
    exact finrank_ne_zero_of_normSq0S_ne_zero (g (T - τ)) y (by decide : 0 < 2) A h hn
  simp only [pointedDissipation, hz, mul_zero, integral_zero]

/-- The actual W entropy of a full kernel is zero at every genuine admitted
positive pair in dimension zero. No diagonal W value is asserted. -/
theorem pointedWEntropy_eq_zero_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    densityWEntropy (g s) (t - s) (fun y => K x t y s) = 0 := by
  have hf : perelmanPotential (Module.finrank ℝ E) (t - s) (fun y => K x t y s) =
      fun _ => 0 := by
    funext y
    simp [perelmanPotential, perelmanDensityPrefactor, hn,
      hK.eq_one_of_finrank_eq_zero_of_compactSpace hn has hst htb x y]
  unfold densityWEntropy
  rw [hf]
  simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn,
    metricScalarAt_eq_zero_of_finrank_eq_zero (g s) hn, hn, Nat.cast_zero,
    add_zero, mul_zero, sub_zero, integral_zero]

end RicciFlow.Bamler.Entropy
