/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Full joint regularity of an actual pulled-back metric family -/

noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric.Family
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] in
/-- Joint smoothness on the entire displayed time set, including its endpoints,
passes through a fixed smooth pullback with the exact inner-product law. -/
theorem jointContMDiffOn_of_pullback_inner
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ univ))
    (G : ℝ → SmoothRiemannianMetric J N) (f : N → M) (hf : ContMDiff J I ∞ f)
    (hinner : ∀ t ∈ A, ∀ x (v w : TangentSpace J x),
      (G t).inner x v w = (g t).inner (f x)
        (mfderiv J I f x v) (mfderiv J I f x w)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × N => (⟨p.2, (G p.1).inner p.2⟩ :
        TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
          (fun x => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ)))
      (A ×ˢ univ) := by
  apply metricCLMSection_jointContMDiffOn_of_chartGram_on G A
  intro x i j
  exact chartGramMatrix_joint_contMDiffOn_of_parametric_pullback g A hg G
    (fun _ => f) (by
      simpa only [Function.uncurry_def, Function.comp_def] using
        (hf.comp contMDiff_snd).of_le (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by
          norm_num)) hinner x i j
end RicciFlow.Geometry.Metric.Family
