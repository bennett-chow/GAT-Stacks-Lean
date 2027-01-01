/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Local C² linearity of the actual Riemannian Hessian. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset Filter
open Geometry.Operator Tensor.Coordinates Geometry.Connection
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem partialDeriv_rows {k : ℕ} (c : Fin k → ℝ) (f : Fin k → E → ℝ)
    {z : E} (hf : ∀ b, DifferentiableAt ℝ (f b) z) (i : Fin (Module.finrank ℝ E)) :
    partialDeriv i (fun y => ∑ b, c b * f b y) z =
      ∑ b, c b * partialDeriv i (f b) z := by
  unfold partialDeriv
  rw [fderiv_fun_sum (fun b _ => (hf b).const_mul (c b))]
  simp only [_root_.sum_apply]
  apply sum_congr rfl
  intro b _
  rw [fderiv_const_mul (hf b)]
  rfl

private theorem iteratedPartialDeriv_rows {k : ℕ} (c : Fin k → ℝ) (f : Fin k → E → ℝ)
    {z : E} (hf : ∀ b, ContDiffAt ℝ 2 (f b) z) (i j : Fin (Module.finrank ℝ E)) :
    partialDeriv i (partialDeriv j (fun y => ∑ b, c b * f b y)) z =
      ∑ b, c b * partialDeriv i (partialDeriv j (f b)) z := by
  have he : ∀ᶠ y in 𝓝 z, ∀ b, DifferentiableAt ℝ (f b) y := by
    apply eventually_all.mpr
    intro b
    exact ((hf b).eventually (by decide)).mono fun y hy => hy.differentiableAt (by norm_num)
  have heq : partialDeriv j (fun y => ∑ b, c b * f b y) =ᶠ[𝓝 z]
      (fun y => ∑ b, c b * partialDeriv j (f b) y) :=
    he.mono fun y hy => partialDeriv_rows c f hy j
  have hdf (b : Fin k) : DifferentiableAt ℝ (partialDeriv j (f b)) z := by
    exact (((hf b).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  unfold partialDeriv at heq ⊢
  rw [heq.fderiv_eq]
  exact partialDeriv_rows c (fun b => partialDeriv j (f b)) hdf i

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Constant matrix row operations commute with the actual Hessian at a point
where the functions are C². No smoothness outside a neighborhood is needed. -/
theorem hessFun_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x) (i : Fin l) :
    hessFun g (fun y => ∑ b, A i b * u b y) x = ∑ b, A i b • hessFun g (u b) x := by
  classical
  have hc (b : Fin k) :
      ContDiffAt ℝ 2 (scalarOnE (I := I) x (u b)) (extChartAt I x x) := by
    unfold Tensor.Coordinates.scalarOnE
    simpa only [contMDiffWithinAt_iff_contDiffWithinAt, I.range_eq_univ,
      contDiffWithinAt_univ, scalarOnE, Function.comp_def] using
      (contMDiffAt_iff_source.mp (hu b))
  have hscalar : scalarOnE (I := I) x (fun y => ∑ b, A i b * u b y) =
      (fun y => ∑ b, A i b * scalarOnE (I := I) x (u b) y) := rfl
  have hchart (a b : Fin (Module.finrank ℝ E)) :
      chartHessianTensor g x (fun y => ∑ j, A i j * u j y) a b x =
        ∑ j, A i j * chartHessianTensor g x (u j) a b x := by
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def, hscalar]
    rw [iteratedPartialDeriv_rows (A i) _ hc a b]
    simp_rw [partialDeriv_rows (A i) _ (fun j => (hc j).differentiableAt (by norm_num))]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro m _
    ring
  ext v w
  simp only [hessFun_apply, hchart, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
/-- The canonical covariant Hessian tensor has the same local C² row rule. -/
theorem hessTensorAt_matrix_rows (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (A : Matrix (Fin l) (Fin k) ℝ) (u : Fin k → M → ℝ) {x : M}
    (hu : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u b) x) (i : Fin l) :
    hessTensorAt g (fun y => ∑ b, A i b * u b y) x =
      ∑ b, A i b • hessTensorAt g (u b) x := by
  classical
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv]
  simp only [hessTensorAt_apply, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]
  have h := congrArg (fun B => B (v 0) (v 1)) (hessFun_matrix_rows g A u hu i)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
end DifferentialGeometry
