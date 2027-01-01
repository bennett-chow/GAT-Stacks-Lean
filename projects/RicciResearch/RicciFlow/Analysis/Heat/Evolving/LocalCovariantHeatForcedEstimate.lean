/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalTensorForcedEstimate
import RicciFlow.Analysis.Sobolev.CovariantHeatFamily
import RicciFlow.Analysis.Sobolev.PrincipalLaplacian

/-! Uniform local maximal-regularity estimates for the actual connection heat
coefficients of a Ricci flow and arbitrary external one-form forcing. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A smooth metric path and bundle potential supplies a positive interval and one bound for all
zero-initial forced connection heat evolutions on the prescribed Sobolev scale. The
operator is the actual geometric principal-plus-lower decomposition. -/
theorem exists_local_covariant_heat_forced_estimates
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b)) (n : ℕ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : timeH1 (TensorHs (g 0) 0 rank (n : ℝ)) T)
        (U : timeL2 (TensorHs (g 0) 0 rank ((n : ℝ) + 2)) T)
        (F : timeL2 (TensorHs (g 0) 0 rank (n : ℝ)) T),
        timeH1.trace0 _ T u = 0 →
        timeL2Inclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) U =
          timeH1.toTimeL2 _ T u →
        ((timeH1.timeDeriv _ T u : ℝ → TensorHs (g 0) 0 rank (n : ℝ)) =ᵐ[timeMeasure T]
          fun q => covariantPrincipalPartHs (g 0) (g q) rank n (U q) +
            covariantHeatLowerOrderHs (g 0) (g q) rank n (V q)
              (tensorHsInclusion (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith) (U q)) + F q) →
        ‖U‖ ≤ B * ‖F‖ ∧
          ∃ v : ℝ → TensorHs (g 0) 0 rank ((n : ℝ) + 1),
            ContinuousOn v (Icc 0 T) ∧ v 0 = 0 ∧
            (∀ q ∈ Icc 0 T,
              tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) (v q) = u.toFun q) ∧
            ∀ q ∈ Icc 0 T, ‖v q‖ ≤ B * ‖F‖ := by
  let A2 := fun q => covariantPrincipalPartHs (g 0) (g q) rank n -
    tensorScaleLaplacian (g := g 0) (r := 0) (s := rank) (n : ℝ)
  have h2 : ContinuousOn A2 (Icc 0 b) :=
    (covariantPrincipalPartHs_continuousOn_of_joint (g 0) rank n g hg).sub continuousOn_const
  have h1 := covariantHeatLowerOrderHs_continuousOn
    (g 0) g rank V (uniqueDiffOn_Icc hb) hg hV n
  have h20 : A2 0 = 0 := by
    dsimp only [A2]
    rw [covariantPrincipalPartHs_self, sub_self]
  obtain ⟨T, hT, hTb, hT1, B, hB, hest⟩ := exists_local_tensor_forced_estimates
    (g 0) 0 rank (n : ℝ) hb A2
    (fun q => covariantHeatLowerOrderHs (g 0) (g q) rank n (V q)) h2 h1 h20
  refine ⟨T, hT, hTb, hT1, B, hB, fun u U F hinit hlink heq => ?_⟩
  apply hest u U F hinit hlink
  filter_upwards [heq] with q hq
  rw [hq]
  dsimp only [A2]
  rw [sub_apply]
  abel

end RicciFlow.Analysis.Heat
