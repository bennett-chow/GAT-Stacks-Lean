/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelEmbeddedDensity
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity

/-! # Actual kernel densities in smooth comparison coordinates

The metric volume factor is the canonical Riemannian Radon--Nikodym density,
not a supplied change-of-variables identity. Apply this on the actual source
and target open submanifolds of a partial comparison diffeomorphism.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The exact pulled-back kernel density relative to a fixed reference metric. -/
def comparisonKernelDensity (q : SmoothRiemannianMetric I M)
    (g : SmoothRiemannianMetric I N) (Φ : M ≃ₘ⟮I, I⟯ N) (ρ : N → ℝ≥0∞) : M → ℝ≥0∞ :=
  fun x => ENNReal.ofReal (riemannianVolumeDensity q (Diffeomorph.pullbackMetric g Φ) x) *
    ρ (Φ x)

/-- The metric volume factor and kernel density give the actual transported
measure in comparison coordinates. The equality is derived from native
Riemannian pullback and volume-density theorems. -/
theorem comparisonKernelDensity_measure
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (Φ : M ≃ₘ⟮I, I⟯ N) (ρ : N → ℝ≥0∞) (hρ : Measurable ρ) :
    (riemannianVolumeMeasure I M q).withDensity (comparisonKernelDensity q g Φ ρ) =
      Measure.map (Φ.symm : N → M) ((riemannianVolumeMeasure I N g).withDensity ρ) := by
  have hJ : Measurable (fun x => ENNReal.ofReal
      (riemannianVolumeDensity q (Diffeomorph.pullbackMetric g Φ) x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff _ _).continuous.measurable
  have hp : Measurable (fun x => ρ (Φ x)) := hρ.comp Φ.continuous.measurable
  unfold comparisonKernelDensity
  rw [show (fun x => ENNReal.ofReal
      (riemannianVolumeDensity q (Diffeomorph.pullbackMetric g Φ) x) * ρ (Φ x)) =
    (fun x => ENNReal.ofReal (riemannianVolumeDensity q
      (Diffeomorph.pullbackMetric g Φ) x)) * (fun x => ρ (Φ x)) from rfl,
    withDensity_mul _ hJ hp, ← riemannianVolumeMeasure_eq_withDensity q
      (Diffeomorph.pullbackMetric g Φ),
    riemannianVolumeMeasure_pullback_withDensity g Φ (fun x => ρ (Φ x)) hp]
  simp only [Φ.apply_symm_apply]

/-- Exact mass transfer on every measurable comparison set, including compact
sets used in the closed-inner diagonal. -/
theorem comparisonKernelDensity_mass
    (q : SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I N)
    (Φ : M ≃ₘ⟮I, I⟯ N) (ρ : N → ℝ≥0∞) (hρ : Measurable ρ)
    {C : Set M} (hC : MeasurableSet C) :
    (riemannianVolumeMeasure I M q).withDensity (comparisonKernelDensity q g Φ ρ) C =
      (riemannianVolumeMeasure I N g).withDensity ρ (Φ '' C) := by
  rw [comparisonKernelDensity_measure q g Φ ρ hρ, Measure.map_apply Φ.symm.continuous.measurable hC]
  congr 1
  ext y
  constructor
  · intro hy
    exact ⟨Φ.symm y, hy, Φ.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    change Φ.symm (Φ x) ∈ C
    simpa only [Φ.symm_apply_apply] using hx

end RicciFlow.VolumeDichotomy
