/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactH1NormalProfileLimit
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularAbsoluteValue

/-! Reflection below a nonnegative level contracts noncompact scalar H1 energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual level reflection of any scalar H1 representative has a genuine
H1 preimage with no larger derivative norm. The level is nonnegative so the
profile preserves zero even on infinite-volume manifolds. -/
theorem exists_tensorH1_level_reflection (g : SmoothRiemannianMetric I M)
    (u : TensorH1Compl g 0 0) {c : ℝ} (hc : 0 ≤ c) :
    ∃ z : TensorH1Compl g 0 0,
      (tensorH1ScalarLpNoncompact g z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => c - |tensorH1ScalarLpNoncompact g u x - c|) ∧
      ‖tensorCovGradL2Compl g 0 0 z‖ ≤ ‖tensorCovGradL2Compl g 0 0 u‖ ∧ ‖z‖ ≤ ‖u‖ := by
  have hp : LipschitzWith 1 (fun t : ℝ => c - |t - c|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left, Real.dist_eq, NNReal.coe_one, one_mul,
      sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  have hp0 : c - |(0 : ℝ) - c| = 0 := by simp [abs_of_nonneg hc]
  let φ (n : ℕ) (t : ℝ) := Real.smoothAbs (1 / ((n : ℝ) + 1)) (-c) -
    Real.smoothAbs (1 / ((n : ℝ) + 1)) (t - c)
  have hs (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    contDiff_const.sub ((Real.smoothAbs.contDiff _).comp (contDiff_id.sub contDiff_const))
  have h0 (n : ℕ) : φ n 0 = 0 := by simp only [φ, zero_sub, sub_self]
  have hl (n : ℕ) : LipschitzWith 1 (φ n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [φ, dist_sub_left, dist_sub_right] using
      (Real.smoothAbs.lipschitzWith (1 / ((n : ℝ) + 1))).dist_le_mul (x - c) (y - c)
  have hlim (t : ℝ) : Tendsto (fun n => φ n t) atTop (𝓝 (c - |t - c|)) := by
    have h := (Real.smoothAbs_normalized_tendsto (-c)).sub
      (Real.smoothAbs_normalized_tendsto (t - c))
    simpa only [sub_sub_sub_cancel_right, abs_neg, abs_of_nonneg hc, φ] using h
  obtain ⟨z, hz, hzd, hzn⟩ := exists_tensorH1_normal_profile_limit
    g u hs h0 hl hp hp0 hlim
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hz]
    exact hp.coeFn_compLp hp0 _
  · simpa only [NNReal.coe_one, one_mul] using hzd
  · simpa only [NNReal.coe_one, one_mul] using hzn
end DifferentialGeometry
