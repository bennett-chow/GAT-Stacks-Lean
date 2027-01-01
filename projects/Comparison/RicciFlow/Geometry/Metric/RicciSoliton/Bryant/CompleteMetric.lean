/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginCompleteness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.GlobalPositiveMetric

/-! # Actual complete positive global steady metrics from Bryant tip data

The same constructed metric has its genuine induced-metric completeness and
exact origin distance. Quantitative asymptotics and steady flow remain separate.
-/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace BryantProfile
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Prescribed negative tip slope and potential value construct one actual global
steady metric with positive sectional curvature, genuine metric completeness
and exact physical origin distance, retaining all original tip data. -/
theorem exists_complete_positive_steady_metric (k b : ℝ) (hk : k < 0)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
      (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0),
      (∀ s, 0 < A s) ∧ B 0 = b ∧ HasDerivAt A k 0 ∧ HasDerivAt B (6 * k) 0 ∧
      let g : SmoothRiemannianMetric 𝓘(ℝ, E) E := radialOriginMetric A hA h0 hne
      let f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := radialOriginPotential B hB
      (∀ (x u v : E), g.inner x u v = radialOriginBilinearField A x u v) ∧
      (∀ x : E, f x = B (‖x‖ ^ 2)) ∧ metricScalarAt g 0 = -36 * k ∧
      f 0 = b ∧ gradientRicciSoliton g f 0 ∧
      (∀ x u v : E, 0 < g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 →
        0 < sectionalCurvature g x u v) ∧ RiemannianMetricComplete g ∧
      ∀ x : E, riemannianEDistOf g 0 x = ENNReal.ofReal ‖x‖ := by
  obtain ⟨A, B, hA, hB, h0, hne, hpos, hB0, hAd, hBd, hgram, hval,
      hscalar, hf0, hsteady, hsec⟩ := exists_global_positive_steady_metric (E := E) k b hk hdim
  exact ⟨A, B, hA, hB, h0, hne, hpos, hB0, hAd, hBd, hgram, hval,
    hscalar, hf0, hsteady, hsec, radialOriginMetric_complete A hA h0 hne,
    radialOriginMetric_edist_origin A hA h0 hne⟩

end BryantProfile
