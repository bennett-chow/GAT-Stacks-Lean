/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarGradient

/-! # Linear action on the two-scalar spatial Gram matrix

In the Gram bound of Bamler III, `Lem_almost_eucl_slice_loc`, the two scalar
coordinates of an almost-Euclidean slice are replaced by an affine change
`ŷ = B (y - c)` with a constant matrix `B` and constant offset `c`. Gradients
ignore the constant offset, so the spatial Gram matrix of `ŷ` is `B G Bᵀ`,
where `G` is the Gram matrix of `y`. Hence its determinant is
`(det B)² det G`. A bound `det (B G Bᵀ) ≤ 4` with `0 < det B` then gives
`√(det G) ≤ 2 / det B`.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The gradient of one affine combination `∑ j, b j * (y j - c j)` of two
differentiable scalars is the corresponding linear combination of their
gradients; the constant offsets drop out. -/
private theorem gradientFun_affine_two (g : SmoothRiemannianMetric I M)
    (b : Fin 2 → ℝ) (y : Fin 2 → M → ℝ) (c : Fin 2 → ℝ) {x : M}
    (hy : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (y i) x) :
    gradientFun g (fun p => ∑ j, b j * (y j p - c j)) x =
      b 0 • gradientFun g (y 0) x + b 1 • gradientFun g (y 1) x := by
  have hterm (j : Fin 2) :
      gradientFun g (fun p => b j * (y j p - c j)) x =
        b j • gradientFun g (y j) x := by
    have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun p => y j p - c j) x :=
      (hy j).sub mdifferentiableAt_const
    have h1 := gradientFun_const_smul g (b j) hd
    have h2 := gradientFun_sub g (hy j) (mdifferentiableAt_const (c := c j)) (x := x)
    rw [gradientFun_const, sub_zero] at h2
    change gradientFun g (b j • fun p => y j p - c j) x = _
    rw [h1, h2]
  have hd (j : Fin 2) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun p => b j * (y j p - c j)) x :=
    ((hy j).sub mdifferentiableAt_const).const_smul (b j)
  simp only [Fin.sum_univ_two]
  rw [gradientFun_add g (hd 0) (hd 1), hterm 0, hterm 1]

/-- **Linear action on the spatial Gram determinant** (Bamler III,
`Lem_almost_eucl_slice_loc`, Gram bound). For a constant matrix `B` and constant
offsets `c`, the spatial two-scalar Gram matrix of the affine coordinates
`ŷ i = ∑ j, B i j * (y j - c j)` is `B G Bᵀ`, with `G` the Gram matrix of `y`.
Hence its determinant is `(det B)² · det G`. -/
theorem spatialTwoScalarGram_linear_det (g : SmoothRiemannianMetric I M)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → M → ℝ) (c : Fin 2 → ℝ) {x : M}
    (hy : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (y i) x) :
    (spatialTwoScalarGram g (fun p => ∑ j, B 0 j * (y j p - c j))
        (fun p => ∑ j, B 1 j * (y j p - c j)) x).det =
      B.det ^ 2 * (spatialTwoScalarGram g (y 0) (y 1) x).det := by
  simp only [spatialTwoScalarGram]
  rw [gradientFun_affine_two g (B 0) y c hy, gradientFun_affine_two g (B 1) y c hy]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [g.symm x (gradientFun g (y 1) x) (gradientFun g (y 0) x)]
  ring

/-- **Square-root Gram bound from the transformed coordinates** (Bamler III,
`Lem_almost_eucl_slice_loc`, Gram bound). If `0 < det B` and the spatial Gram
determinant of the affine coordinates `ŷ = B (y - c)` is at most `4`, then the
square root of the Gram determinant of `y` is at most `2 / det B`. -/
theorem sqrt_det_spatialTwoScalarGram_le_of_linear (g : SmoothRiemannianMetric I M)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → M → ℝ) (c : Fin 2 → ℝ) {x : M}
    (hy : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (y i) x) (hB : 0 < B.det)
    (hle : (spatialTwoScalarGram g (fun p => ∑ j, B 0 j * (y j p - c j))
        (fun p => ∑ j, B 1 j * (y j p - c j)) x).det ≤ 4) :
    Real.sqrt (spatialTwoScalarGram g (y 0) (y 1) x).det ≤ 2 / B.det := by
  rw [spatialTwoScalarGram_linear_det g B y c hy] at hle
  rw [le_div_iff₀ hB, ← Real.sqrt_sq hB.le, ← Real.sqrt_mul' _ (sq_nonneg _)]
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  linarith

end RicciFlow.Analysis.Manifold.Coarea
