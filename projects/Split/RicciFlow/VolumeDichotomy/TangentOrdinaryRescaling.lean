/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.RicciFlow
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! Positive parabolic scaling of the actual prepared compactness-package
Ricci-flow predicate. Adapted from BamlerStructure's
Geometry/Flow/RicciFlow/ParabolicScaling.lean to its closed-slab local-extension
field; this workspace does not expose that newer module's separate predicate. -/
set_option autoImplicit false
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Exact endpoint-safe Ricci equations survive the positive affine old clock. -/
theorem tangent_isRicciFlowOn_parabolic {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : IsRicciFlowOn g J) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsRicciFlowOn (rescaledMetricFamily g c hc t₀)
      ((fun s => t₀ + s / c) ⁻¹' J) := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    have h := rescaledMetricFamily_locallySmooth
      (hg.locallySmooth (t₀+a/c) ha (t₀+b/c) hb
        (add_le_add le_rfl (div_le_div_of_nonneg_right hab hc.le))) c hc t₀
    have htime (s : ℝ) : c*(t₀+s/c-t₀) = s := by field_simp; ring
    simpa only [htime, rescaledMetricFamily] using h
  · intro s hs x v w
    have htime : HasDerivAt (fun s : ℝ => t₀ + s / c) (1 / c) s :=
      ((hasDerivAt_id s).div_const c).const_add t₀
    have h := ((hg.equation (t₀ + s / c) hs x v w).comp s htime.hasDerivWithinAt
      (show MapsTo (fun s => t₀ + s / c) ((fun s => t₀ + s / c) ⁻¹' J) J from
        fun _ ht => ht)).const_mul c
    convert h using 1
    · ext r
      simp only [rescaledMetricFamily, scaleMetric_inner, Function.comp_def]
    · rw [rescaledMetricFamily, ricciTensor_scaleMetric]
      field_simp

end RicciFlow.VolumeDichotomy
