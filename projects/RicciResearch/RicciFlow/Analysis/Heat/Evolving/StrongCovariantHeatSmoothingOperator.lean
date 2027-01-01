/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatOperator
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatAllOrderRegularization
import RicciFlow.Analysis.Parabolic.TimeH1Evaluation

/-! Positive-time connection heat regularization is bounded between its Sobolev
spaces, as a consequence of spatial regularization and the closed graph theorem. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- At every positive time the strong connection heat evolution is a unique bounded
linear map from its natural initial trace space to any higher integer
Sobolev order. Its canonical inclusion agrees with every strong solution
of the same geometric initial-value problem. -/
theorem exists_unique_strong_covariant_heat_smoothing_operator
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
    (n k : ℕ) (q : SmoothRiemannianMetric I M) {t : ℝ} (ht : t ∈ Ioc 0 b) :
    ∃! B : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ) →L[ℝ]
        TensorHs q 0 rank ((n + k + 1 : ℕ) : ℝ),
      ∀ (u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ))
        (p : timeH1 (TensorHs q 0 rank (n : ℝ)) b ×
          timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) b),
        IsStrongCovariantHeatSolution q g rank V n b u0 p →
        tensorHsInclusion (by exact_mod_cast (show n ≤ n + k + 1 by omega) :
          (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ)) (B u0) = p.1.toFun t := by
  obtain ⟨S, hS, _⟩ := exists_unique_strong_covariant_heat_solution_operator g rank V hb hg hV n q
  let X := TensorHs q 0 rank (n : ℝ)
  let Y := TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)
  let D := TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)
  let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by exact_mod_cast (show n ≤ n + k + 1 by omega) :
      (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ))
  let Eval := (timeH1Evaluation ⟨ht.1.le, ht.2⟩).comp
    ((ContinuousLinearMap.fst ℝ (timeH1 X b) (timeL2 Y b)).comp S)
  have hex (u0 : D) : ∃! y, J y = Eval u0 := by
    obtain ⟨v, _, hv⟩ := (hS u0).exists_continuous_trace_order hg hV k ht.1 ht.2
    refine ⟨v t, hv t ⟨le_rfl, ht.2⟩, fun y hy => ?_⟩
    apply tensorHsInclusion_injective
      (show (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) by exact_mod_cast (show n ≤ n + k + 1 by omega))
    exact hy.trans (hv t ⟨le_rfl, ht.2⟩).symm
  obtain ⟨B, hB, huniq⟩ := ContinuousLinearMap.exists_unique_solution_operator J Eval hex
  refine ⟨B, ?_, fun R hR => huniq R ?_⟩
  · intro u0 p hp
    have he : p = S u0 :=
      (exists_unique_strong_covariant_heat_solution g rank V hb hg hV n q u0).unique hp (hS u0)
    rw [he]
    exact congrArg (fun A : D →L[ℝ] X => A u0) hB
  · apply ContinuousLinearMap.ext
    intro u0
    exact hR u0 (S u0) (hS u0)

end RicciFlow.Analysis.Heat
