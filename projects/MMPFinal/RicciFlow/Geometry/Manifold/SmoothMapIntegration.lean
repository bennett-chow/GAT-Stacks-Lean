/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapSeminorms
import RicciFlow.Analysis.WeightedSphereMomentsContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Continuous integration of smooth scalar functions

The canonical forgetful map from the genuine smooth topology to continuous
functions is linear and continuous. Composing it with integration gives the
fixed-measure integral, including actual Riemannian volume on compact manifolds.
-/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace SmoothMapTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The canonical forgetful map to continuous functions as a continuous linear map. -/
def toContinuousMapCLM : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →L[ℝ] C(M, ℝ) where
  toFun := toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_toContinuousMap

/-- The continuous linear forgetful map preserves the underlying function. -/
@[simp]
theorem toContinuousMapCLM_apply (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    toContinuousMapCLM f x = f x := rfl

section Measure

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Integration against a fixed finite Borel measure in the genuine smooth topology. -/
def integralCLM (μ : Measure M) [IsFiniteMeasure μ] : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →L[ℝ] ℝ :=
  (ContinuousMap.integralCLM μ).comp toContinuousMapCLM

/-- The smooth integration operator is the Bochner integral of the actual function. -/
@[simp]
theorem integralCLM_apply (μ : Measure M) [IsFiniteMeasure μ]
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : integralCLM μ f = ∫ x, f x ∂μ := by
  change ContinuousMap.integralCLM μ (toContinuousMap f) = _
  rw [ContinuousMap.integralCLM_apply]
  rfl

/-- The fixed-measure integral is continuous in the smooth scalar topology. -/
theorem continuous_integral (μ : Measure M) [IsFiniteMeasure μ] :
    Continuous (fun f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => ∫ x, f x ∂μ) :=
  (integralCLM μ).continuous.congr (integralCLM_apply μ)

end Measure

section Riemannian

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integration for the genuine volume of a fixed smooth Riemannian metric is continuous. -/
theorem continuous_riemannianIntegral
    (g : DifferentialGeometry.SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ =>
      ∫ x, f x ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let μ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact continuous_integral μ

end Riemannian
end SmoothMapTopology
