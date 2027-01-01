/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Analysis.Heat.Evolving.UniformDensityContract
import RicciFlow.Geometry.Metric.ExponentialNaturality

/-!
# Uniform density laws under identity changes of model

The actual exponential map, metric distance and evolving volume pass through
the model change. In particular the terminal Gaussian limit retains its exact
tangent ball, and the ordered entropy tails retain their actual metric balls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Manifold RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold J ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ F)]

/-- The compact-parameter quantifiers, exact Gaussian phase, metric tangent
balls and global envelope all survive an identity change of finite-dimensional model. -/
theorem UniformClosedDensityControl.identity_model_pullback
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : UniformClosedDensityControl g K a b)
    (Φ : M ≃ₘ⟮J, I⟯ M) (hΦ : ∀ x, Φ x = x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    UniformClosedDensityControl (fun r => Diffeomorph.pullbackMetricCross (g r) Φ) K a b := by
  have hdist (T : ℝ) (x y : M) :
      riemannianEDistOf (Diffeomorph.pullbackMetricCross (g T) Φ) x y =
        riemannianEDistOf (g T) x y := by
    simpa only [hΦ] using riemannianEDistOf_pullbackMetricCross (g T) Φ x y
  refine ⟨?_, ?_⟩
  · simpa only [hdim, hdist] using h.1
  · intro S hS hSab R hR ε hε
    filter_upwards [h.2 S hS hSab R hR ε hε] with τ hτ T hT p v hv
    let L : TangentSpace J p →L[ℝ] TangentSpace I p := mfderiv J I Φ p
    have hi : (g T).inner p (L v) (L v) =
        (Diffeomorph.pullbackMetricCross (g T) Φ).inner p v v := by
      have hh := (Diffeomorph.pullbackMetricCross_inner (g T) Φ p v v).symm
      change (g T).inner (Φ p) (L v) (L v) = _ at hh
      erw [hΦ p] at hh
      exact hh
    have he : expMap (Diffeomorph.pullbackMetricCross (g T) Φ) p (Real.sqrt τ • v) =
        expMap (g T) p (Real.sqrt τ • L v) := by
      have hh := expMap_pullbackCross (g T) Φ
        (RiemannianMetricComplete.of_compact _) p (Real.sqrt τ • v)
      simp only [hΦ, map_smul] at hh
      erw [hΦ p] at hh
      exact hh
    have hv' : (g T).inner p (L v) (L v) ≤ R ^ 2 := hi ▸ hv
    simpa only [hdim, hi, ← he] using hτ T hT p (L v) hv'

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
