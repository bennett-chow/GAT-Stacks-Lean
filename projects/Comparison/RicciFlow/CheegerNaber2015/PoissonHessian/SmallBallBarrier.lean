/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonDatum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # A compact nonnegative barrier of quadratic height on a small intrinsic ball -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2 Analysis

def barrierFactor (n : ℕ) : ℝ := 1 + 16 / annularCutoffForcing n

theorem barrierFactor_pos (n : ℕ) : 0 < barrierFactor n := by
  unfold barrierFactor
  positivity [(annular_cutoff_forcing_gap_properties n).1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A uniform supersolution with nonnegative global values and exact forcing minus one. -/
theorem exists_nonnegative_small_ball_barrier (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1 / 4) (hfar : 6 * r ≤ (riemannianEDistOf g x y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g x (30 * r))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ S : compactlySupportedSmoothFunctions I M,
      (∀ z, 0 ≤ S.val z ∧ S.val z ≤ barrierFactor (Module.finrank ℝ E) * r ^ 2) ∧
      ∀ z ∈ riemannianBallOf g x r, laplacian (LeviCivita g) g S.val z = -1 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let N := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
  let A := barrierFactor (Module.finrank ℝ E) * r ^ 2
  have hA : 0 ≤ A := mul_nonneg (barrierFactor_pos _).le (sq_nonneg _)
  have hscale : 0 < 16 * r ^ 2 := by positivity
  have hre : 16 * r ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (by linarith : 0 ≤ r + 1 / 4)]
  have hk : -N/(16 * r ^ 2) ≤ -N := (div_le_iff₀ hscale).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hre (show 0≤N from Nat.cast_nonneg _)])
  have hR : ricciBoundedBelowOn g (riemannianBallOf g x (30 * r)) (-N/(16 * r ^ 2)) :=
    fun z hz v =>
      (mul_le_mul_of_nonneg_right hk (metric_inner_self_nonneg g z v)).trans (hRic z hz v)
  obtain ⟨P,hP,hΔP⟩ := exists_compact_poisson_datum_on_ball g hg hn x y hr zero_le_one hfar hR
  let K := riemannianClosedBallOf g x r ∪ tsupport (P.val : M → ℝ)
  have hK : IsCompact K := (hg.closedEBall_isCompact x r).union P.property
  obtain ⟨χ,hχ,hc,hχ1,_,hχr⟩ := exists_mfd_bump (I := I) hK isOpen_univ (subset_univ K)
  let F (z : M) := A * χ z - P.val z
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := (contMDiff_const.mul hχ).sub P.val.contMDiff
  have hFc : HasCompactSupport F := (hc.mul_left (f := fun _ => A)).sub P.property
  refine ⟨⟨⟨F,hF⟩,hFc⟩, ?_, ?_⟩
  · intro z
    have hPz : 0 ≤ P.val z ∧ P.val z ≤ A := by
      simpa only [A,barrierFactor,one_mul] using hP z
    have hχz := hχr (mem_range_self z)
    change 0 ≤ A * χ z - P.val z ∧ A * χ z - P.val z ≤ A
    refine ⟨?_,by linarith only [mul_le_mul_of_nonneg_left hχz.2 hA,hPz.1]⟩
    by_cases hs : z ∈ tsupport (P.val : M → ℝ)
    · have he : χ z = 1 :=
        (hχ1.filter_mono (nhds_le_nhdsSet (show z ∈ K from Or.inr hs))).eq_of_nhds
      simpa only [he,mul_one,sub_nonneg] using hPz.2
    · rw [image_eq_zero_of_notMem_tsupport hs,sub_zero]
      exact mul_nonneg hA hχz.1
  · intro z hz
    have hzK : z ∈ K := Or.inl (show riemannianEDistOf g x z < ENNReal.ofReal r from hz).le
    have he : F =ᶠ[𝓝 z] fun w => A - P.val w := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hzK)] with w hw
      change χ w = 1 at hw
      simp only [F,hw,mul_one]
    change laplacian (LeviCivita g) g F z = -1
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (contMDiffAt_const.sub P.val.contMDiff.contMDiffAt) he,
      laplacian_sub_at_of_contMDiffAt (LeviCivita g) g contMDiffAt_const
        P.val.contMDiff.contMDiffAt,laplacian_const,hΔP z hz,zero_sub]

end DifferentialGeometry.PoissonHessian
