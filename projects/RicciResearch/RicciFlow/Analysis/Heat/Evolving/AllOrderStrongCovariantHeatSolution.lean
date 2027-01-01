/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalStrongCovariantHeatSolution
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatInclusion

/-! Smooth initial covariant-tensor data produce compatible strong connection heat solutions
at every integer Sobolev order on the same full time interval. -/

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

/-- For smooth initial covariant-tensors, all Sobolev-order solutions exist on the
same prescribed interval and agree under the canonical inclusions. -/
theorem exists_compatible_strong_covariant_heat_solutions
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
    ∃ p : ∀ n : ℕ, timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
        timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b,
      (∀ n, IsStrongCovariantHeatSolution q g rank V n b
        (ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) η) (p n)) ∧
      ∀ n m (hnm : n ≤ m), strongCovariantInclusion q rank hnm b (p m) = p n := by
  classical
  have hex (n : ℕ) := exists_unique_strong_covariant_heat_solution g rank V hb hg hV n q
    (ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) η)
  choose p hp huniq using hex
  refine ⟨p, hp, ?_⟩
  intro n m hnm
  apply huniq n
  have h := (hp m).inclusion hnm
  rw [tensorHsInclusion_ccTensorToHs] at h
  exact h

end RicciFlow.Analysis.Heat
