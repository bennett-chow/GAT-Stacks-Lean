/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletResolventIdentities
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDensity
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# The initial-value limit of the variational Dirichlet resolvent

The variational equation supplies a lower pairing bound against arbitrary H¹
competitors. Its quantitative H¹-input error estimate, contraction, and density
give strong convergence to the identity as the positive parameter tends to zero.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- Every H¹ competitor supplies a lower bound for the actual resolvent pairing. -/
theorem weightedResolventDirichletL2_pairing_lower
    (τ : ℝ) (hτ : 0 < τ) (f : L2) (v : H1ComplDirichlet g) :
    2 * inner ℝ (H1ComplDirichletToLp g v) f - dirichletResolventBilin g τ v v ≤
      inner ℝ (weightedResolventDirichletL2 g τ hτ f) f := by
  let u := weightedResolventDirichlet g τ hτ f
  have hu := weightedResolventDirichlet_bilin_eq g τ hτ f u
  have hv := weightedResolventDirichlet_bilin_eq g τ hτ f v
  have hsym : dirichletResolventBilin g τ v u = dirichletResolventBilin g τ u v := by
    simp only [dirichletResolventBilin_apply]
    rw [real_inner_comm v u,
      real_inner_comm (H1ComplDirichletToLp g v) (H1ComplDirichletToLp g u)]
  have hnonneg : 0 ≤ dirichletResolventBilin g τ (v - u) (v - u) :=
    (sq_nonneg _).trans (norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin g hτ.le (v - u))
  simp only [map_sub, sub_apply] at hnonneg
  rw [hsym, hu, hv] at hnonneg
  change 2 * inner ℝ (H1ComplDirichletToLp g v) f - dirichletResolventBilin g τ v v ≤
    inner ℝ (H1ComplDirichletToLp g u) f
  linarith

/-- The squared L² resolvent error on an H¹ input is bounded by its parameter times the H¹ norm
squared. -/
theorem weightedResolventDirichletL2_H1_error
    (τ : ℝ) (hτ : 0 < τ) (v : H1ComplDirichlet g) :
    ‖weightedResolventDirichletL2 g τ hτ (H1ComplDirichletToLp g v) -
      H1ComplDirichletToLp g v‖ ^ 2 ≤ τ * ‖v‖ ^ 2 := by
  let f := H1ComplDirichletToLp g v
  have hlow := weightedResolventDirichletL2_pairing_lower g τ hτ f v
  have hquad := weightedResolventDirichletL2_quadratic g τ hτ f
  rw [dirichletResolventBilin_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hlow
  rw [norm_sub_sq_real]
  change ‖weightedResolventDirichletL2 g τ hτ f‖ ^ 2 -
    2 * inner ℝ (weightedResolventDirichletL2 g τ hτ f) f + ‖f‖ ^ 2 ≤ τ * ‖v‖ ^ 2
  change 2 * ‖f‖ ^ 2 - (τ * ‖v‖ ^ 2 + (1 - τ) * ‖f‖ ^ 2) ≤ _ at hlow
  nlinarith [mul_nonneg hτ.le (sq_nonneg ‖f‖)]

/-- The actual Dirichlet resolvent tends strongly to the identity at parameter zero. -/
theorem tendsto_weightedResolventDirichletL2_zero (f : L2) :
    Tendsto (fun τ : {τ : ℝ // 0 < τ} => weightedResolventDirichletL2 g τ.1 τ.2 f)
      (comap Subtype.val (𝓝 (0 : ℝ))) (𝓝 f) := by
  let R := fun τ : {τ : ℝ // 0 < τ} => weightedResolventDirichletL2 g τ.1 τ.2
  let l : Filter {τ : ℝ // 0 < τ} := comap Subtype.val (𝓝 (0 : ℝ))
  have hequi : Equicontinuous (fun τ x => R τ x) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r)
      (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
    intro x y τ
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact norm_weightedResolventDirichletL2_apply_le g τ.1 τ.2 _
  have hclosed := hequi.isClosed_setOfPred_tendsto (l := l)
    (continuous_id : Continuous (fun x : L2 => x))
  refine (denseRange_H1ComplDirichletToLp g).induction_on f
    (p := fun f => Tendsto (fun τ => R τ f) l (𝓝 f)) hclosed ?_
  intro v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun τ => ‖R τ (H1ComplDirichletToLp g v) - H1ComplDirichletToLp g v‖ ^ 2)
      l (𝓝 0) := by
    apply squeeze_zero (g := fun τ : {τ : ℝ // 0 < τ} => τ.1 * ‖v‖ ^ 2)
      (fun _ => sq_nonneg _)
      (fun τ => weightedResolventDirichletL2_H1_error g τ.1 τ.2 v)
    simpa only [zero_mul] using
      (tendsto_comap : Tendsto (Subtype.val : {τ : ℝ // 0 < τ} → ℝ) l (𝓝 0)).mul_const (‖v‖ ^ 2)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
