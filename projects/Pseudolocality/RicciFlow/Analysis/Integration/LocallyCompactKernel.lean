/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSupportManifoldHessian
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! # Integrals of smooth kernels with locally common compact support -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Topology ContDiff Manifold
namespace RicciFlow.Analysis.Integration

/-- A uniform distance support bound gives one compact set for all nearby base
points in a proper metric space. -/
theorem exists_locally_common_compact_support_of_distance_bound
    {X : Type*} [MetricSpace X] [ProperSpace X] (k : X × X → ℝ) {r : ℝ}
    (hs : ∀ x y, k (x, y) ≠ 0 → dist x y ≤ r) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ K : Set X, IsCompact K ∧
      ∀ z ∈ U, ∀ y ∉ K, k (z, y) = 0 := by
  refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    Metric.closedBall x (1 + r), isCompact_closedBall _ _, ?_⟩
  intro z hz y hy
  by_contra hn
  apply hy
  rw [Metric.mem_closedBall, dist_comm]
  have hz' : dist x z < 1 := by simpa only [Metric.mem_ball, dist_comm] using hz
  exact (dist_triangle x z y).trans (add_le_add hz'.le (hs z y hn))

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]

/-- A common compact support near the base point permits an arbitrary continuous
weight. The integral is smooth there and both intrinsic derivative orders commute
with this same integral, with integrability included. -/
theorem smooth_integral_of_locally_common_compact_support
    (g : SmoothRiemannianMetric I M) (μ : Measure N) [IsFiniteMeasureOnCompacts μ]
    (k : M × N → ℝ) (hk : ContMDiff (I.prod J) 𝓘(ℝ) ∞ k)
    (φ : N → ℝ) (hφ : Continuous φ)
    {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {K : Set N} (hK : IsCompact K)
    (hsupp : ∀ z ∈ U, ∀ y ∉ K, k (z, y) = 0) :
    Integrable (fun y => φ y * k (x, y)) μ ∧
    ContMDiffAt I 𝓘(ℝ) ∞ (fun z => ∫ y, φ y * k (z, y) ∂μ) x ∧
    ∀ v w : TangentSpace I x,
      (Integrable (fun y => φ y * mvfderiv I (fun z => k (z, y)) x v) μ ∧
        mvfderiv I (fun z => ∫ y, φ y * k (z, y) ∂μ) x v =
          ∫ y, φ y * mvfderiv I (fun z => k (z, y)) x v ∂μ) ∧
      (Integrable (fun y => φ y * hessFun g (fun z => k (z, y)) x v w) μ ∧
        hessFun g (fun z => ∫ y, φ y * k (z, y) ∂μ) x v w =
          ∫ y, φ y * hessFun g (fun z => k (z, y)) x v w ∂μ) := by
  obtain ⟨χ, hχ, hcχ, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (subset_univ K)
  let ψ : N → ℝ := fun y => χ y * φ y
  have hψ : Continuous ψ := χ.continuous.mul hφ
  have hcψ : HasCompactSupport ψ := (show HasCompactSupport (χ : N → ℝ) from hcχ).smul_right
  have he (z : M) (hz : z ∈ U) (y : N) : ψ y * k (z, y) = φ y * k (z, y) := by
    by_cases hy : y ∈ K
    · have hχy : χ y = 1 := hχ hy
      simp only [ψ, hχy, one_mul]
    · simp only [hsupp z hz y hy, mul_zero]
  have heI : (fun z => ∫ y, ψ y * k (z, y) ∂μ) =ᶠ[𝓝 x]
      (fun z => ∫ y, φ y * k (z, y) ∂μ) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact integral_congr_ae (Eventually.of_forall (he z hz))
  have hIs := hk.integral_smul_compact_support μ k ψ hψ hcψ
  have hik : Integrable (fun y => ψ y * k (x, y)) μ :=
    (hψ.mul (hk.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      hcψ.smul_right
  refine ⟨hik.congr (Eventually.of_forall (he x hx)),
    hIs.contMDiffAt.congr_of_eventuallyEq heI.symm, ?_⟩
  intro v w
  have hd (y : N) : ψ y * mvfderiv I (fun z => k (z, y)) x v =
      φ y * mvfderiv I (fun z => k (z, y)) x v := by
    by_cases hy : y ∈ K
    · have hχy : χ y = 1 := hχ hy
      simp only [ψ, hχy, one_mul]
    · have hz : (fun z => k (z, y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hx] with z hz
        exact hsupp z hz y hy
      have hd0 : mvfderiv I (fun z => k (z, y)) x = 0 := by
        ext v
        rw [mvfderiv_real_eq_mfderiv, hz.mfderiv_eq]
        simp
      rw [hd0]
      simp
  have hh (y : N) : ψ y * hessFun g (fun z => k (z, y)) x v w =
      φ y * hessFun g (fun z => k (z, y)) x v w := by
    by_cases hy : y ∈ K
    · have hχy : χ y = 1 := hχ hy
      simp only [ψ, hχy, one_mul]
    · have hz : (fun z => k (z, y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hx] with z hz
        exact hsupp z hz y hy
      have hh0 := congrArg (fun F => F x v w) (hessFun_smul g 0 (fun _ : M => (0 : ℝ)))
      simp only [zero_smul, Pi.zero_apply, Pi.zero_def] at hh0
      change hessFun g (fun _ : M => (0 : ℝ)) x v w = 0 at hh0
      rw [hessFun_congr g hz, hh0]
      simp
  obtain ⟨hid, hed⟩ := mvfderiv_integral_mul_compact_support isOpen_univ μ k
    hk.contMDiffOn ψ hψ hcψ (mem_univ x) v
  obtain ⟨hih, heh⟩ := hessian_integral_mul_compact_support isOpen_univ g μ k
    hk.contMDiffOn ψ hψ hcψ (mem_univ x) v w
  refine ⟨⟨hid.congr (Eventually.of_forall hd), ?_⟩,
    ⟨hih.congr (Eventually.of_forall hh), ?_⟩⟩
  · have heD : mvfderiv I (fun z => ∫ y, ψ y * k (z, y) ∂μ) x =
        mvfderiv I (fun z => ∫ y, φ y * k (z, y) ∂μ) x := by
      ext v
      unfold mvfderiv
      rw [heI.mfderiv_eq, heI.eq_of_nhds]
      rfl
    rw [← heD, hed]
    exact integral_congr_ae (Eventually.of_forall hd)
  · rw [← hessFun_congr g heI, heh]
    exact integral_congr_ae (Eventually.of_forall hh)

end RicciFlow.Analysis.Integration
