/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.MovingJets
import RicciFlow.CheegerNaber2015.RegularConvergence.SupportComparison

/-! Uniform scalar convergence in any moving harmonic chart implies convergence of first jets
when the invariant gradients and Hessians are uniformly bounded. -/
noncomputable section
open Set Metric Filter Manifold
open scoped ContDiff Manifold Topology NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
open Tensor0SBundle PoissonHessian
variable {n : ℕ}
local notation "E" => Coordinates n

theorem norm_second_derivative_comp_chart_le {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r m L : ℝ} {φ : OpenPartialHomeomorph E M}
    (h : IsEllipticChart g m L o r φ) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    (z : coordinateBall n r) {G H : ℝ} (hH : 0 ≤ H) (hg : Real.sqrt (normGradSqFun g f (φ z)) ≤ G)
    (hh : Real.sqrt (normSq0S g (φ z) 2 (hessTensorAt g f (φ z))) ≤ H) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) (z : E)‖ ≤ (n * modelBasisBound n)^2 *
        (coordinateMetricBound n L * H + chartHessianDrift n m r * coordinateSlope n L G) := by
  have hG := (Real.sqrt_nonneg _).trans hg
  have hC : 0 ≤ coordinateMetricBound n L := sq_nonneg _
  have hS := coordinateSlope_nonneg n h.ellipticity.upper_nonneg hG
  have hDr := chartHessianDrift_nonneg n m h.chart.radius_pos
  apply norm_bilinear_le_of_entries _ (by positivity)
  intro i j
  apply (abs_secondEntry_le_intrinsic h hf.contMDiffOn z i j).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hh hC)
    (mul_le_mul_of_nonneg_left (norm_fderiv_comp_le h hf.contMDiffOn z hg) hDr)

theorem fderiv_convergence_in_moving_charts {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
    {o : ∀ i, M i} {r m L s : ℝ} (hsr : s ≤ r)
    {φ : ∀ i, OpenPartialHomeomorph E (M i)} (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {f : ∀ i, M i → ℝ} (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f i)) {G H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i z, Real.sqrt (normGradSqFun (g i) (f i) z) ≤ G)
    (hh : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (hessTensorAt (g i) (f i) z)) ≤ H)
    {u : E → ℝ} (hconv : ∀ K : Set E, IsCompact K → K ⊆ ball 0 s →
      TendstoUniformlyOn (fun i => f i ∘ φ i) u atTop K) :
    ∀ K : Set E, IsCompact K → K ⊆ ball 0 s →
      TendstoUniformlyOn (fun i => fderiv ℝ (f i ∘ φ i)) (fderiv ℝ u) atTop K := by
  let C := (n * modelBasisBound n)^2 * (coordinateMetricBound n L * H +
    chartHessianDrift n m r * coordinateSlope n L G)
  have hsm i : ContDiffOn ℝ ∞ (f i ∘ φ i) (ball 0 s) :=
    ((h i).chart.contDiffOn_scalar_comp (hf i).contMDiffOn).mono (ball_subset_ball hsr)
  apply (contDiffOn_and_fderiv_convergence_of_interior_holder (α := 1) zero_lt_one
    (fun i x hx => ((hsm i).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    ?_ hconv).2
  intro K _ hK
  refine ⟨C.toNNReal, fun i => ?_⟩
  apply LipschitzOnWith.holderOnWith
  apply LipschitzOnWith.mono _ hK
  apply (convex_ball (0 : E) s).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z hz
    exact (((hsm i).contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (m := 1) (by simp))
      |>.differentiableAt one_ne_zero
  · intro z hz
    let w : coordinateBall n r := ⟨z, ball_subset_ball hsr hz⟩
    change ‖fderiv ℝ (fderiv ℝ (f i ∘ φ i)) z‖ ≤ (C.toNNReal : ℝ)
    exact (norm_second_derivative_comp_chart_le (h i) (hf i) w hH (hg i _) (hh i _)).trans
      (Real.le_coe_toNNReal _)

end DifferentialGeometry.HarmonicRadius
