/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSolution
import RicciFlow.Analysis.Parabolic.StrongTensorTrace
import RicciFlow.Analysis.Parabolic.TimeL2Inclusion

/-! Every strong connection heat solution has a continuous natural Sobolev trace,
including both endpoints. This is the actual field used for restarting. -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The natural H^(n+1) trace of every strong connection heat solution is continuous
through both endpoints, equals the prescribed initial datum, and represents
the same time evolution and spatial field. -/
theorem IsStrongCovariantHeatSolution.exists_continuous_trace
    {q : SmoothRiemannianMetric I M} {g : ℝ → SmoothRiemannianMetric I M}
    {rank : ℕ} {V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank}
    {n : ℕ} {T : ℝ} {u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)}
    {p : timeH1 (TensorHs q 0 rank (n : ℝ)) T ×
      timeL2 (TensorHs q 0 rank ((n + 2 : ℕ) : ℝ)) T}
    (hp : IsStrongCovariantHeatSolution q g rank V n T u0 p) (hT : 0 < T) :
    ∃ v : ℝ → TensorHs q 0 rank ((n + 1 : ℕ) : ℝ),
      ContinuousOn v (Icc 0 T) ∧ v 0 = u0 ∧
      (∀ t ∈ Icc 0 T, tensorHsInclusion
        (by exact_mod_cast Nat.le_add_right n 1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (v t) =
          p.1.toFun t) ∧
      v =ᵐ[timeMeasure T] fun t => tensorHsInclusion
        (by exact_mod_cast Nat.add_le_add_left (show 1 ≤ 2 by omega) n :
          ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ)) (p.2 t) := by
  let J := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))
  let U := J.compLpL 2 (timeMeasure T) p.2
  have hU : timeL2Inclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) U =
      timeH1.toTimeL2 _ T p.1 := (timeL2Inclusion_trans_apply _ _ p.2).trans hp.field_eq
  obtain ⟨v, hv, hlink, hae⟩ := exists_continuous_strong_tensor_trace hT p.1 U hU
  let K := tensorHsInclusion (g := q) (r := 0) (s := rank)
    (by norm_num : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1)
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 1 :
        (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (K (v t)) = p.1.toFun t := by
    change tensorHsInclusion _ (tensorHsInclusion _ (v t)) = _
    rw [← tensorHsInclusion_trans_apply]
    exact hlink t ht
  refine ⟨fun t => K (v t), K.continuous.comp_continuousOn hv, ?_, hpoint, ?_⟩
  · apply tensorHsInclusion_injective (by exact_mod_cast Nat.le_add_right n 1 :
      (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    rw [hpoint 0 ⟨le_rfl, hT.le⟩, timeH1.toFun_zero, hp.initial_trace]
  · filter_upwards [hae, J.coeFn_compLpL (p := 2) (μ := timeMeasure T) p.2]
      with t hv hJ
    rw [hv]
    change K (tensorHsInclusion _ (J.compLpL 2 (timeMeasure T) p.2 t)) = _
    rw [hJ]
    change tensorHsInclusion _ (tensorHsInclusion _ (tensorHsInclusion _ (p.2 t))) = _
    rw [← tensorHsInclusion_trans_apply, ← tensorHsInclusion_trans_apply]

end RicciFlow.Analysis.Heat
