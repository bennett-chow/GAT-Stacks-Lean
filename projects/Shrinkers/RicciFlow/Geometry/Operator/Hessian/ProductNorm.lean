/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Product
import RicciFlow.Geometry.Operator.Hessian.OrthonormalComponents
import RicciFlow.Geometry.Metric.ProductBasis
/-! # Exact Hessian norm decomposition on a Riemannian product

The mixed block is counted twice, using symmetry of the actual smooth Hessian.
Both diagonal blocks are the Hessians of the corresponding slice functions.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Operator
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable [I.Boundaryless] [J.Boundaryless]

/-- The two diagonal Hessian squares plus twice the mixed block square give
exactly the full Hessian square of an arbitrary smooth product function. -/
theorem normSq_hessian_product
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u) (x : M × N)
    (B : Module.Basis ι ℝ (TangentSpace I x.1))
    (C : Module.Basis κ ℝ (TangentSpace J x.2))
    (hB : ∀ i j, g.inner x.1 (B i) (B j) = if i = j then 1 else 0)
    (hC : ∀ i j, h.inner x.2 (C i) (C j) = if i = j then 1 else 0) :
    normSq0S (g.prod h) x 2 (hessTensorAt (g.prod h) u x) =
      normSq0S g x.1 2 (hessTensorAt g (fun p => u (p, x.2)) x.1) +
      normSq0S h x.2 2 (hessTensorAt h (fun q => u (x.1, q)) x.2) +
      2 * ∑ i, ∑ j, (hessFun (g.prod h) u x (B i, 0) (0, C j)) ^ 2 := by
  let P : Module.Basis (ι ⊕ κ) ℝ (TangentSpace (I.prod J) x) := B.prod C
  have hP : ∀ i j, (g.prod h).inner x (P i) (P j) = if i = j then 1 else 0 :=
    SmoothRiemannianMetric.prod_basis_orthonormal g h x B C hB hC
  have hl (i : ι) : P (Sum.inl i) = ((B i, 0) : TangentSpace (I.prod J) x) := by
    exact Prod.ext (B.prod_apply_inl_fst C i) (B.prod_apply_inl_snd C i)
  have hr (j : κ) : P (Sum.inr j) = ((0, C j) : TangentSpace (I.prod J) x) := by
    exact Prod.ext (B.prod_apply_inr_fst C j) (B.prod_apply_inr_snd C j)
  have ht := normSq_hessTensorAt_eq_sum_sq (g.prod h) u x P hP
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib] at ht
  simp_rw [hl, hr, hessFun_product_left g h hu,
    hessFun_product_right g h hu] at ht
  have hc : (∑ j, ∑ i, (hessFun (g.prod h) u x (0, C j) (B i, 0)) ^ 2) =
      ∑ i, ∑ j, (hessFun (g.prod h) u x (B i, 0) (0, C j)) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : ℝ => a ^ 2)
      (hessFun_symm_of_boundaryless (g.prod h) hu x (0, C j) (B i, 0))
  rw [hc] at ht
  rw [normSq_hessTensorAt_eq_sum_sq g _ _ B hB, normSq_hessTensorAt_eq_sum_sq h _ _ C hC]
  linarith only [ht]

end DifferentialGeometry.Geometry.Operator
