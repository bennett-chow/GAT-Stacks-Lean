/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AllOrderStrongCovariantHeatSolution
import RicciFlow.Analysis.Sobolev.CovariantSmoothReconstruction

/-! Actual spatially smooth covariant-tensor fields representing the strong connection heat
evolution at every Sobolev order on the full closed time interval. -/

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

/-- Smooth covariant-tensor data produce a family of spatially smooth fields,
continuous in every integer Sobolev norm and representing the compatible
strong connection heat evolution on the entire interval. Joint smoothness in space
and time is a separate regularity statement. -/
theorem exists_spatially_smooth_covariant_heat_evolution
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
    ∃ (F : ℝ → SmoothCcTensor q 0 rank)
      (p : ∀ n : ℕ, timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
        timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b),
      F 0 = η ∧
      (∀ n, IsStrongCovariantHeatSolution q g rank V n b
        (ccTensorToHs q rank ((n + 1 : ℕ) : ℝ) η) (p n)) ∧
      (∀ n m (hnm : n ≤ m), strongCovariantInclusion q rank hnm b (p m) = p n) ∧
      (∀ (n : ℕ) t, t ∈ Icc 0 b → ccTensorToHs q rank (n : ℝ) (F t) = (p n).1.toFun t) ∧
      ∀ n : ℕ, ContinuousOn (fun t => ccTensorToHs q rank (n : ℝ) (F t)) (Icc 0 b) := by
  classical
  obtain ⟨p, hp, hcompat⟩ := exists_compatible_strong_covariant_heat_solutions g rank V hb hg hV q η
  have hex (t : ℝ) (ht : t ∈ Icc 0 b) :
      ∃ S : SmoothCcTensor q 0 rank, ∀ n : ℕ, ccTensorToHs q rank (n : ℝ) S = (p n).1.toFun t := by
    apply exists_smooth_of_compatible_covariant_sobolev q rank (fun n => (p n).1.toFun t)
    intro n m hnm
    have h := congrArg (fun a => a.1.toFun t) (hcompat n m hnm)
    rwa [strongCovariantInclusion_toFun q rank hnm b (p m) ht] at h
  let F : ℝ → SmoothCcTensor q 0 rank := fun t =>
    if ht : t ∈ Icc 0 b then (hex t ht).choose else η
  have hF (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 b) :
      ccTensorToHs q rank (n : ℝ) (F t) = (p n).1.toFun t := by
    dsimp only [F]
    rw [dite_eq_left ht]
    exact (hex t ht).choose_spec n
  refine ⟨F, p, ?_, hp, hcompat, hF, ?_⟩
  · apply ccTensorToHs_injective q rank ((0 : ℕ) : ℝ)
    have h := hF 0 0 ⟨le_rfl, hb.le⟩
    rw [timeH1.toFun_zero, (hp 0).initial_trace, tensorHsInclusion_ccTensorToHs] at h
    exact h
  · intro n
    exact (p n).1.continuousOn_toFun.congr (fun t ht => hF n t ht)

end RicciFlow.Analysis.Heat
