/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.GradientRatioCutoffs
import DifferentialGeometry.Analysis.Parabolic.Bernstein.Cutoff
import DifferentialGeometry.Geometry.Metric.Family.Stationary

/-!
# Actual stationary parabolic barrier cutoffs on complete manifolds

The geometric cutoff construction supplies every field of the pinned parabolic
barrier structure, including compact support and an error tending to zero.
-/

noncomputable section
namespace DifferentialGeometry.Analysis.Parabolic
open Bundle _root_.Manifold Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem nonempty_stationary_parabolicBarrierCutoffSequence
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) (a : ℝ) (ha : 0 < a)
    (hRic : ricciBoundedBelowOn g univ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * a))
    (T : ℝ) : Nonempty (ParabolicBarrierCutoffSequence (stationaryMetricFamily g) T o) := by
  obtain ⟨χ, hχ, hχc, hχr, hχo, hχg, hχl⟩ :=
    exists_small_gradient_ratio_laplacian_cutoffs g hg hn o a ha hRic
  let C := 4 * a * ricciCutoffGapBound (Module.finrank ℝ E)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (ricci_cutoff_gap_bound_pos (by omega)).le
  refine ⟨{
    chi := fun N _ x => χ N x
    err := fun N => C / ((N : ℝ) + 1)
    support := fun N => tsupport (χ N)
    err_nonneg := fun N => div_nonneg hC (by positivity)
    err_tendsto := ?_
    support_compact := hχc
    support_zero := ?_
    range := fun N _ x _ => hχr N x
    center_exhausts := fun _ _ => Eventually.of_forall hχo
    joint_cont := fun N => ((hχ N).continuous.comp continuous_snd).continuousOn
    lowerSupport := ?_
  }⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    simpa only [mul_zero, mul_one_div] using h
  · intro N _ _ x hx
    exact image_eq_zero_of_notMem_tsupport hx
  · intro N t ht _ x _
    refine {
      phi := fun _ y => χ N y
      eq_at := rfl
      lower_nhds := Eventually.of_forall fun p => ⟨(hχr N p.2).1, le_rfl⟩
      time_diff := differentiableWithinAt_const _
      space_diff_nhds := Eventually.of_forall ((hχ N).mdifferentiable (by simp))
      grad_diff := (gradientFun_contMDiffAt g (hχ N).contMDiffAt).mdifferentiableAt (by simp)
      grad_sq_le := hχg N x
      parabolic_le := ?_
    }
    have he : parabolicOperatorWithDrift (stationaryMetricFamily g) T
        (fun _ _ => 0) (fun _ y => χ N y) t x = -laplacian (LeviCivita g) g (χ N) x := by
      simp only [parabolicOperatorWithDrift, heatOperatorWithDrift_zero_drift,
        heatOperator_eq_laplacianAt, laplacianAt, stationaryMetricFamily,
        derivWithin_fun_const, Pi.zero_apply, zero_sub, LeviCivita_eq_leviCivitaConnectionOfMetric]
    rw [he]
    exact (neg_le_abs _).trans (hχl N x)
end DifferentialGeometry.Analysis.Parabolic

end
