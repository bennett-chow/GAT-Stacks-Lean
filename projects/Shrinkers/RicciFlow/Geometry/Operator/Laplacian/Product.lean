/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Product
import RicciFlow.Geometry.Metric.ProductBasis
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace

/-! # The Laplacian of a coupled function on a product -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [I.Boundaryless] [J.Boundaryless]

private theorem laplacian_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (B : Module.Basis ι ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    laplacian (LeviCivita g) g f x = ∑ i, hessFun g f x (B i) (B i) := by
  classical
  let e := Fintype.equivFin ι
  have he : ∀ i j, g.inner x (B.reindex e i) (B.reindex e j) =
      if i = j then 1 else 0 := by
    intro i j
    simp only [Module.Basis.reindex_apply, hB, e.symm.injective.eq_iff]
  calc
    _ = ∑ i, hessFun g f x (B.reindex e i) (B.reindex e i) :=
      laplacian_eq_sum_hessFun g f hf x (B.reindex e) he
    _ = _ := by
      simpa only [Module.Basis.reindex_apply] using
        e.symm.sum_comp (fun i => hessFun g f x (B i) (B i))

theorem laplacian_product_slices
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : M × N → ℝ} (hu : ContMDiff (I.prod J) 𝓘(ℝ) ∞ u) (x : M × N) :
    laplacian (LeviCivita (g.prod h)) (g.prod h) u x =
      laplacian (LeviCivita g) g (fun p => u (p, x.2)) x.1 +
      laplacian (LeviCivita h) h (fun q => u (x.1, q)) x.2 := by
  classical
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x.1
  obtain ⟨C, hC⟩ := exists_orthonormal_basis h x.2
  have hleft : ContMDiff I 𝓘(ℝ) ∞ (fun p => u (p, x.2)) :=
    hu.comp (contMDiff_id.prodMk contMDiff_const)
  have hright : ContMDiff J 𝓘(ℝ) ∞ (fun q => u (x.1, q)) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  let P : Module.Basis
      (Fin (Module.finrank ℝ (TangentSpace I x.1)) ⊕
       Fin (Module.finrank ℝ (TangentSpace J x.2))) ℝ
      (TangentSpace (I.prod J) x) := B.prod C
  have hl (i) : P (Sum.inl i) = ((B i, 0) : TangentSpace (I.prod J) x) :=
    Prod.ext (B.prod_apply_inl_fst C i) (B.prod_apply_inl_snd C i)
  have hr (i) : P (Sum.inr i) = ((0, C i) : TangentSpace (I.prod J) x) :=
    Prod.ext (B.prod_apply_inr_fst C i) (B.prod_apply_inr_snd C i)
  rw [laplacian_trace (g.prod h) hu x P (g.prod_basis_orthonormal h x B C hB hC),
    laplacian_eq_sum_hessFun g _ hleft x.1 B hB,
    laplacian_eq_sum_hessFun h _ hright x.2 C hC,
    Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [hl]
    exact hessFun_product_left g h hu x (B i) (B i)
  · apply Finset.sum_congr rfl
    intro i _
    rw [hr]
    exact hessFun_product_right g h hu x (C i) (C i)
end DifferentialGeometry.Geometry.Operator
