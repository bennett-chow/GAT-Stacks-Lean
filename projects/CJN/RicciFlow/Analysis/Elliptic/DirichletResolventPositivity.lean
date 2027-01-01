/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.DirichletContractions

/-!
# Positivity of the Dirichlet resolvent

The absolute-value competitor has the same L² mass, no larger Dirichlet energy,
and no smaller pairing with nonnegative forcing. The variational equation and
coercivity identify the solution with this competitor.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)

local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

/-- The variational Dirichlet resolvent preserves almost-everywhere nonnegativity. -/
theorem weightedResolventDirichletL2_nonneg (τ : ℝ) (hτ : 0 < τ) (f : L2)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure I_hs M g), 0 ≤ f x) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I_hs M g), 0 ≤ weightedResolventDirichletL2 g τ hτ f x := by
  let u := weightedResolventDirichlet g τ hτ f
  obtain ⟨v, ⟨habs, hvn⟩, _⟩ := exists_unique_abs_H1ComplDirichlet g u
  have hmass : inner ℝ (H1ComplDirichletToLp g v) (H1ComplDirichletToLp g v) =
      inner ℝ (H1ComplDirichletToLp g u) (H1ComplDirichletToLp g u) := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [habs] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_abs (H1ComplDirichletToLp g u x)]
  have henergy : dirichletResolventBilin g τ v v ≤ dirichletResolventBilin g τ u u := by
    simp only [dirichletResolventBilin_apply, hmass]
    have hvn2 := (sq_le_sq₀ (norm_nonneg v) (norm_nonneg u)).mpr hvn
    simp only [real_inner_self_eq_norm_sq]
    linarith [mul_le_mul_of_nonneg_left hvn2 hτ.le]
  have hlin : inner ℝ (H1ComplDirichletToLp g u) f ≤ inner ℝ (H1ComplDirichletToLp g v) f := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
    filter_upwards [habs, hf] with x hx hfx
    simp only [hx, RCLike.inner_apply, conj_trivial]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hfx
  have hsym : dirichletResolventBilin g τ v u = dirichletResolventBilin g τ u v := by
    simp only [dirichletResolventBilin_apply]
    rw [real_inner_comm u v,
      real_inner_comm (H1ComplDirichletToLp g u) (H1ComplDirichletToLp g v)]
  have hu := weightedResolventDirichlet_bilin_eq g τ hτ f u
  have hv := weightedResolventDirichlet_bilin_eq g τ hτ f v
  have hnonpos : dirichletResolventBilin g τ (v - u) (v - u) ≤ 0 := by
    simp only [map_sub, sub_apply]
    rw [hsym]
    change dirichletResolventBilin g τ v v - dirichletResolventBilin g τ u v -
      (dirichletResolventBilin g τ u v - dirichletResolventBilin g τ u u) ≤ 0
    linarith
  have hz : H1ComplDirichletToLp g (v - u) = 0 := by
    have hsq :=
      (norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin g hτ.le (v - u)).trans hnonpos
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (H1ComplDirichletToLp g (v - u))]
  have hvu : v = u := by
    apply sub_eq_zero.mp
    apply H1ComplDirichletToLp_injective g
    simpa only [map_zero] using hz
  rw [hvu] at habs
  filter_upwards [habs] with x hx
  change 0 ≤ H1ComplDirichletToLp g u x
  rw [hx]
  exact abs_nonneg _

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
