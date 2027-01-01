/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SpatiallySmoothCovariantHeatEvolution
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatTimeDerivative
import RicciFlow.Analysis.Sobolev.CovariantHeatFamily

/-! Smooth initial covariant-tensor data produce a spatially smooth connection heat
evolution whose time derivative satisfies the actual equation in every
integer Sobolev space, including one-sided derivatives at the endpoints. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The constructed spatially smooth connection heat evolution has the prescribed
initial value and satisfies the actual connection heat equation pointwise in time in
every integer Sobolev space. Endpoints use derivatives within the interval. -/
theorem exists_sobolev_differentiable_covariant_heat_evolution
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 rank) :
    ∃ F : ℝ → SmoothCcTensor q 0 rank, F 0 = η ∧
      (∀ n : ℕ, ContinuousOn (fun t => ccTensorToHs q rank (n : ℝ) (F t)) (Icc 0 b)) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q rank (n : ℝ) (F r))
          (covariantHeatHs q (g t) rank n (V t)
            (ccTensorToHs q rank ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, p, hF0, hp, hcompat, hF, hcont⟩ :=
    exists_spatially_smooth_covariant_heat_evolution g rank V hb hg hV q η
  refine ⟨F, hF0, hcont, ?_⟩
  intro n t ht
  have hH := covariantHeatHs_continuousOn q g rank V (uniqueDiffOn_Icc hb) hg hV n
  have hD := compatible_strong_covariant_heat_time_derivative q g rank V b
    (fun n => ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) η) p hp hcompat n hH ht
  rw [← hF (n + 2) t ht] at hD
  exact hD.congr (fun r hr => hF n r hr) (hF n t ht)

end RicciFlow.Analysis.Heat
