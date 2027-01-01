/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.SmoothMetricIntegration
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-!
# Riemannian integration over a finite cover

The multiplier is the actual cardinality of every fiber. The real Bochner
integral law retains degree zero and sigma-compact, possibly noncompact bases.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual pinned finite-sheet measure identity gives the real integral multiplier. -/
theorem integral_comp_localPullMetric_of_encard [SigmaCompactSpace M] [SigmaCompactSpace N]
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (k : ℕ)
    (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞)) (f : C(N, ℝ)) :
    (∫ x, f (π x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) M (localPullMetric g π hπ)) =
      (k : ℝ) * ∫ y, f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) N g := by
  rw [← integral_map_of_stronglyMeasurable π.contMDiff.continuous.measurable
    f.continuous.stronglyMeasurable]
  rw [riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (localPullMetric g π hπ) g hπ rfl k hk, integral_smul_measure]
  simp


/-- The real total volumes have the actual finite-sheet multiplier. -/
theorem riemannianTotalVolume_localPullMetric_of_encard [CompactSpace M] [CompactSpace N]
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (k : ℕ)
    (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞)) :
    riemannianTotalVolume (localPullMetric g π hπ) =
      (k : ℝ) * riemannianTotalVolume g := by
  rw [riemannianTotalVolume_eq_integral_one, riemannianTotalVolume_eq_integral_one]
  exact integral_comp_localPullMetric_of_encard π hπ g k hk (ContinuousMap.const N 1)

end DifferentialGeometry.Integral.Measure
