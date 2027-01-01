/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.DirichletNormalContractions

/-!
# Constant upper bounds for the actual Dirichlet resolvent

The positive-threshold test in the actual variational equation proves preservation
of every nonnegative constant upper bound, without requiring nonnegative data.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

theorem weightedResolventDirichletL2_le_const
    (τ : ℝ) (hτ : 0 < τ) (F : L2) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I_hs M g, F x ≤ c) :
    ∀ᵐ x ∂riemannianVolumeMeasure I_hs M g, weightedResolventDirichletL2 g τ hτ F x ≤ c := by
  let u := weightedResolventDirichlet g τ hτ F
  let J := H1ComplDirichletToLp g
  obtain ⟨w, hw, he⟩ := exists_dirichlet_positive_threshold g u hc
  have hEn : 0 ≤ ‖w‖ ^ 2 - ‖J w‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_H1ComplDirichletToLp_apply_le g w)
    linarith
  have hE : 0 ≤ inner ℝ u w - inner ℝ (J u) (J w) := hEn.trans he
  have hvar := weightedResolventDirichlet_variational g τ hτ F w
  change inner ℝ (J u) (J w) + τ * (inner ℝ u w - inner ℝ (J u) (J w)) =
    inner ℝ (J w) F at hvar
  have hnonpos : inner ℝ (J u - F) (J w) ≤ 0 := by
    rw [inner_sub_left]
    nlinarith [mul_nonneg hτ.le hE, real_inner_comm F (J w)]
  have hsq : ‖J w‖ ^ 2 ≤ inner ℝ (J u - F) (J w) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
    filter_upwards [hw, hF, Lp.coeFn_sub (J u) F] with x hx hFx hsub
    change J w x = max (J u x - c) 0 at hx
    simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hx]
    by_cases hxc : 0 ≤ J u x - c
    · rw [max_eq_left hxc]
      nlinarith [mul_nonneg (sub_nonneg.mpr hFx) hxc]
    · rw [max_eq_right (le_of_not_ge hxc)]
      simp
  have hz : J w = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (J w)]
  change (J w : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g]
    (fun x => max (J u x - c) 0) at hw
  rw [hz] at hw
  filter_upwards [hw, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I_hs M g)] with x hx hz0
  change J u x ≤ c
  have heq : max (J u x - c) 0 = 0 := hx.symm.trans hz0
  have hm := le_max_left (J u x - c) 0
  rw [heq] at hm
  linarith

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
