/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.Nash
import RicciFlow.Analysis.Heat.Evolving.KernelPullbackGeometry

/-! # Exact pointed Nash entropy under a cross-model diffeomorphism

The actual source measure transports the kernel entropy integral. Dimension
equality is derived from the tangent equivalence at the supplied pole.
The identity applies to the total definition, with no kernel or flow premise.
-/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N]

/-- Pullback preserves the exact original-reference Nash definition. No
positive-dimension, Ricci, kernel, integrability or time-order premise is needed. -/
theorem pointedNashEntropy_pullbackCross
    (g : ℝ → SmoothRiemannianMetric J N) (K : KernelFunction N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (s t : ℝ) (x : M) :
    pointedNashEntropy (fun r => Diffeomorph.pullbackMetricCross (g r) Φ)
      (fun y v z u => K (Φ y) v (Φ z) u) s t x =
        pointedNashEntropy g K s t (Φ x) := by
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    let L := Φ.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0) x
    exact L.toLinearEquiv.finrank_eq
  unfold pointedNashEntropy
  rw [integral_sliceVolume_pullbackCross g Φ s
    (fun y => K (Φ x) t y s * Real.log (K (Φ x) t y s)), hdim]

end RicciFlow.Bamler.Entropy
