/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.ProductNorm
import RicciFlow.Geometry.Operator.Hessian.ParallelField
import RicciFlow.Geometry.Connection.EuclideanParallel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Disjoint Hessian rows on a product with a Euclidean factor

The gradients of all horizontal coordinate derivatives and the vertical
Hessian square together are bounded by the full Hessian square, with
coefficient one. The canonical Euclidean product metric is used and its
horizontal fields are proved parallel. No curvature or compactness assumption
on the other factor is needed.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {V F K N ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold J ∞ N] [T2Space N] [Fintype ι]

/-- Horizontal derivative energies and the vertical Hessian occupy disjoint
parts of the full Hessian; the unused mixed square is nonnegative. -/
theorem sum_horizontal_gradient_sq_add_vertical_hessian_le
    (h : SmoothRiemannianMetric J N)
    {u : V × N → ℝ} (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u)
    (B : OrthonormalBasis ι ℝ V) (x : V × N) :
    let g := (DifferentialGeometry.euclideanMetric (E := V)).prod h
    (∑ i, normGradSqFun g (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)) x) +
      normSq0S h x.2 2 (hessTensorAt h (fun y => u (x.1, y)) x.2) ≤
        normSq0S g x 2 (hessTensorAt g u x) := by
  classical
  let e := DifferentialGeometry.euclideanMetric (E := V)
  let g := e.prod h
  change (∑ i, normGradSqFun g (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)) x) +
    normSq0S h x.2 2 (hessTensorAt h (fun y => u (x.1, y)) x.2) ≤
      normSq0S g x 2 (hessTensorAt g u x)
  obtain ⟨C, hC⟩ := exists_orthonormal_basis h x.2
  let B₀ : Module.Basis ι ℝ (TangentSpace 𝓘(ℝ, V) x.1) := B.toBasis
  have hB : ∀ i j, e.inner x.1 (B₀ i) (B₀ j) = if i = j then 1 else 0 :=
    fun i j => B.inner_eq_ite i j
  let P : Module.Basis (ι ⊕ Fin (Module.finrank ℝ (TangentSpace J x.2))) ℝ
      (TangentSpace (𝓘(ℝ, V).prod J) x) := B₀.prod C
  have hP : ∀ i j, g.inner x (P i) (P j) = if i = j then 1 else 0 :=
    SmoothRiemannianMetric.prod_basis_orthonormal e h x B₀ C hB hC
  have hl (i : ι) : P (Sum.inl i) =
      ((B i, 0) : TangentSpace (𝓘(ℝ, V).prod J) x) :=
    Prod.ext (B₀.prod_apply_inl_fst C i) (B₀.prod_apply_inl_snd C i)
  have hr (j) : P (Sum.inr j) =
      ((0, C j) : TangentSpace (𝓘(ℝ, V).prod J) x) :=
    Prod.ext (B₀.prod_apply_inr_fst C j) (B₀.prod_apply_inr_snd C j)
  have hD (i : ι) :
      normGradSqFun g (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)) x =
        ∑ j, (hessFun g u x (P j) (B i, 0)) ^ 2 := by
    let Y : ContMDiffSection 𝓘(ℝ, V) V ∞ (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
      ⟨fun _ => B i, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
    let Z : ContMDiffSection J F ∞ (TangentSpace J : N → Type _) := 0
    let W := productVectorField Y Z
    have hW : (LeviCivita g) W x = 0 := by
      ext v
      exact leviCivita_euclidean_product_horizontal_const h (B i) x v
    exact normGradSq_directionalDerivative_eq_sum_sq_of_parallel g hu W x hW P hP
  have hsum :
      (∑ i, normGradSqFun g (fun q => mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0)) x) =
        normSq0S e x.1 2 (hessTensorAt e (fun p => u (p, x.2)) x.1) +
        ∑ i, ∑ j, (hessFun g u x (B i, 0) (0, C j)) ^ 2 := by
    simp_rw [hD]
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp_rw [hl, hr]
    apply congrArg₂ (fun a b : ℝ => a + b)
    · apply (Finset.sum_comm).trans
      apply Eq.trans _ (normSq_hessTensorAt_eq_sum_sq e _ _ B₀ hB).symm
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun a : ℝ => a ^ 2) (hessFun_product_left e h hu x (B₀ i) (B₀ j))
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun a : ℝ => a ^ 2)
        (hessFun_symm_of_boundaryless g hu x (0, C j) (B i, 0))
  have htotal := normSq_hessian_product e h hu x B₀ C hB hC
  have hcross : 0 ≤ ∑ i, ∑ j, (hessFun g u x (B i, 0) (0, C j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [hsum]
  change normSq0S g x 2 (hessTensorAt g u x) =
    normSq0S e x.1 2 (hessTensorAt e (fun p => u (p, x.2)) x.1) +
    normSq0S h x.2 2 (hessTensorAt h (fun q => u (x.1, q)) x.2) +
    2 * ∑ i, ∑ j, (hessFun g u x (B i, 0) (0, C j)) ^ 2 at htotal
  nlinarith only [htotal, hcross]

end DifferentialGeometry.Geometry.Operator
