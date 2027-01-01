/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SpatiallySmoothHodgeEvolution
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeTimeDerivative
import RicciFlow.Analysis.Sobolev.HodgeOperatorContinuity

/-! Smooth initial covector data produce a spatially smooth Hodge
evolution whose time derivative satisfies the actual equation in every
integer Sobolev space, including one-sided derivatives at the endpoints. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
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

/-- The constructed spatially smooth Hodge evolution has the prescribed
initial value and satisfies the actual Hodge equation pointwise in time in
every integer Sobolev space. Endpoints use derivatives within the interval. -/
theorem exists_sobolev_differentiable_hodge_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 1) :
    ∃ F : ℝ → SmoothCcTensor q 0 1, F 0 = η ∧
      (∀ n : ℕ, ContinuousOn (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc 0 b)) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
          (hodgeOneFormHs q (g t) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, p, hF0, hp, hcompat, hF, hcont⟩ :=
    exists_spatially_smooth_hodge_evolution g hb hg hflow q η
  refine ⟨F, hF0, hcont, ?_⟩
  intro n t ht
  have hH := hodgeOneFormHs_continuousOn_of_flow q g (uniqueDiffOn_Icc hb) hg hflow n
  have hD := compatible_strong_hodge_time_derivative q g b
    (fun n => ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) η) p hp hcompat n hH ht
  rw [← hF (n + 2) t ht] at hD
  exact hD.congr (fun r hr => hF n r hr) (hF n t ht)

end RicciFlow.Analysis.Heat
