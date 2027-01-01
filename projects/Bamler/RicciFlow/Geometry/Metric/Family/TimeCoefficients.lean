/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Actual time coefficients from local endpoint smoothness -/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local endpoint extensions give smooth actual time coefficients on the whole
specified time set, for every fixed pair of tangent vectors. -/
theorem LocallySmoothOn.contDiffOn_inner
    {g : ℝ → SmoothRiemannianMetric I M} {S : Set ℝ} (hg : LocallySmoothOn g S)
    (x : M) (v w : TangentSpace I x) :
    ContDiffOn ℝ ∞ (fun t => (g t).inner x v w) S := by
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun t : ℝ => (t, x)) S := contMDiffOn_id.prodMk contMDiffOn_const
  have hmetric := hg.contMDiffOn.comp hcurve (fun t ht => ⟨ht, mem_univ x⟩)
  have hv : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun _ : ℝ => TotalSpace.mk' E (E := TangentSpace I) x v) S := contMDiffOn_const
  have hw : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun _ : ℝ => TotalSpace.mk' E (E := TangentSpace I) x w) S := contMDiffOn_const
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := fun _ : ℝ => x) hmetric hv hw
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (g t).inner x v w) S := by
    intro t ht
    have h := happ t ht
    rw [Bundle.contMDiffWithinAt_totalSpace] at h
    exact h.2
  exact hs.contDiffOn
end RicciFlow.Geometry.Metric.Family
