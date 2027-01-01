/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Family.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Pointwise metric variation determines the actual Riemannian volume density. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Matrix
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem trace_inverse_gram_variation
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (B : Module.Basis ι ℝ V) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : V →ₗ[ℝ] V)
    (hG : IsUnit (Matrix.of (fun i j => g (B i) (B j))).det) :
    Matrix.trace ((Matrix.of (fun i j => g (B i) (B j)))⁻¹ *
      Matrix.of (fun i j => g (A (B i)) (B j) + g (B i) (A (B j)))) =
      2 * LinearMap.trace ℝ V A := by
  let G : Matrix ι ι ℝ := Matrix.of (fun i j => g (B i) (B j))
  let C := LinearMap.toMatrix B B A
  have hleft (i j : ι) : g (A (B i)) (B j) = (C.transpose * G) i j := by
    rw [← B.sum_repr (A (B i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, C, G, Matrix.of_apply,
      LinearMap.toMatrix_apply]
  have hright (i j : ι) : g (B i) (A (B j)) = (G * C) i j := by
    rw [← B.sum_repr (A (B j))]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply,
      C, G, Matrix.of_apply, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hD : Matrix.of (fun i j => g (A (B i)) (B j) + g (B i) (A (B j))) =
      C.transpose * G + G * C := by
    ext i j
    exact congrArg₂ (· + ·) (hleft i j) (hright i j)
  change Matrix.trace (G⁻¹ * _) = _
  rw [hD, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_mul_cycle', ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv G hG, Matrix.one_mul,
    Matrix.nonsing_inv_mul_cancel_left G C hG, Matrix.trace_transpose,
    LinearMap.trace_eq_matrix_trace ℝ B A]
  ring

/-- An infinitesimal metric variation of the form g(Au,v)+g(u,Av)
changes its volume density at rate trace(A). Only the actual pointwise
derivatives are needed; no regularity of a whole metric family is assumed. -/
theorem hasDerivAt_riemannianVolumeDensity_of_inner_variation
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : M) (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hg : ∀ v w : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x v w)
        ((g t).inner x (A v) w + (g t).inner x v (A w)) t) :
    HasDerivAt (fun s => riemannianVolumeDensity q (g s) x)
      (LinearMap.trace ℝ (TangentSpace I x) A * riemannianVolumeDensity q (g t) x) t := by
  classical
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x
  let B := chartBasisFamily (I := I) x hx
  let D : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of (fun i j => (g t).inner x (A (B i)) (B j) +
      (g t).inner x (B i) (A (B j)))
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun s => chartGramMatrixFamily (I := I) g x x s i j) (D i j) t := by
    simpa only [chartGramMatrixFamily_apply, chartGramMatrix_apply,
      B, chartBasisFamily_apply, D, Matrix.of_apply] using hg (B i) (B j)
  have htrace : Matrix.trace ((chartGramMatrixFamily (I := I) g x x t)⁻¹ * D) =
      2 * LinearMap.trace ℝ (TangentSpace I x) A := by
    have hG : IsUnit (chartGramMatrix (g t) x x).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt (chartGramMatrix_det_pos (g t) x hx))
    have hG' : IsUnit (Matrix.of (fun i j => (g t).inner x (B i) (B j))).det := by
      simpa only [B, chartBasisFamily_apply, chartGramMatrix] using hG
    simpa only [chartGramMatrixFamily_apply, chartGramMatrix, B, chartBasisFamily_apply,
      D, ContinuousLinearMap.toBilinForm_apply] using
      trace_inverse_gram_variation B ((g t).inner x).toBilinForm A hG'
  have hd := hasDerivAt_chartDensityFamily_eq_half_trace_inv_mul g x t hx D hentry
  rw [htrace] at hd
  have heq (s : ℝ) : riemannianVolumeDensity q (g s) x =
      chartDensityFamily (I := I) g x x s / chartDensity q x x :=
    riemannianVolumeDensity_apply_of_mem_chart_source q (g s) x (mem_chart_source H x)
  simp only [heq]
  apply (hd.div_const (chartDensity q x x)).congr_deriv
  change (1 / 2 * (2 * LinearMap.trace ℝ (TangentSpace I x) A) *
      chartDensityFamily (I := I) g x x t) / chartDensity q x x = _
  ring
end DifferentialGeometry.Integral.Measure
