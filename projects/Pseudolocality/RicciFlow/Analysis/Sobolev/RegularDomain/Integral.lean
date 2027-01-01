/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.SublevelVolume

/-! # Exact integrals and integrability on the same regular domain -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {m : ℕ} {H M : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (MorseModel (m + 1)) H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (SublevelSpace f a) :=
  borel (SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (SublevelSpace f a) := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
  (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hr : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Actual canonical-volume restriction preserves integrability, in both directions. -/
theorem integrable_regular_sublevel_iff (u : M → V) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Integrable (fun x : SublevelSpace f a => u x.val)
      (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
        (SublevelSpace f a) (sublevelMetric I g f a hf hr)) ↔
      IntegrableOn u {x | f x ≤ a} (riemannianVolumeMeasure I M g) := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  let : SigmaCompactSpace (SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  have he : Topology.IsClosedEmbedding (Subtype.val : SublevelSpace f a → M) :=
    (isClosed_le hf.continuous (continuous_const (y := a))).isClosedEmbedding_subtypeVal
  have h := he.measurableEmbedding.integrable_map_iff
    (μ := riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
      (SublevelSpace f a) (sublevelMetric I g f a hf hr)) (g := u)
  rw [map_riemannianVolumeMeasure_sublevelMetric I g f a hf hr] at h
  exact h.symm

/-- A test supported in the retained sublevel has exactly its original whole-space integral. -/
theorem integral_regular_sublevel_of_support (u : M → V)
    (hs : Function.support u ⊆ {x | f x ≤ a}) :
    letI := manifoldSublevelEuclideanChartedSpace I f a hf hr
    letI := manifoldSublevelEuclidean_isManifold I f a hf hr
    letI : SigmaCompactSpace (SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    (∫ x : SublevelSpace f a, u x.val
      ∂riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace (m + 1))
        (SublevelSpace f a) (sublevelMetric I g f a hf hr)) =
      ∫ x, u x ∂riemannianVolumeMeasure I M g := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hr
  let := manifoldSublevelEuclidean_isManifold I f a hf hr
  rw [integral_sublevelMetric_eq_setIntegral I g f a hf hr u]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hu
  exact hx (hs hu)
end RicciFlow.Analysis.Sobolev
