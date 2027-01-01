/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GaussBonnet.Pfaffian
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Curvature.ScalarSectional
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Identification of the curvature Pfaffian with the intrinsic quadratic expression
in the Riemann, Ricci and scalar curvatures of a four-dimensional smooth metric. -/
noncomputable section

open Bundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.FourManifold

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle
local notation "Idx" => Fin 4

private def slotPair {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun s := (s 0, s 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv s := by funext i; fin_cases i <;> simp
  right_inv p := by simp

private def slotQuadruple {α : Type*} : (Idx → α) ≃ ((α × α) × α) × α where
  toFun s := (((s 0, s 1), s 2), s 3)
  invFun p i := if i = 0 then p.1.1.1 else if i = 1 then p.1.1.2 else if i = 2 then p.1.2 else p.2
  left_inv s := by funext i; fin_cases i <;> simp
  right_inv p := by simp

private theorem sum_pairs {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ s, f s = ∑ i, ∑ j, f (slotPair.symm (i,j)) := by
  rw [← Fintype.sum_prod_type (fun p : α × α => f (slotPair.symm p))]
  exact (Equiv.sum_comp slotPair.symm f).symm

private theorem sum_quadruples {α : Type*} [Fintype α] (f : (Idx → α) → ℝ) :
    ∑ s, f s = ∑ i, ∑ j, ∑ k, ∑ l, f (slotQuadruple.symm (((i,j),k),l)) := by
  have h := (Equiv.sum_comp slotQuadruple.symm f).symm
  simp only [Fintype.sum_prod_type] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- The matrix of the Riemann tensor of the given metric in the given four-frame.
The last pair are the two input slots of the curvature form, by pair exchange. -/
def frameCurvature (g : SmoothRiemannianMetric I M) {x : M}
    (b : Idx → TangentSpace I x) (i j k l : Idx) : ℝ :=
  metricRm04StandardAt g x (b i) (b j) (b k) (b l)

private theorem frameCurvature_ricci (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (x : M) (b : Idx → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Idx) :
    ricciTraceOnFourFrame (frameCurvature g b) i j = ricciTensor g x (b i) (b j) := by
  let e := finCongr hdim
  have hbe (k l) : g.inner x (b (e k)) (b (e l)) = if k = l then 1 else 0 := by
    simp only [hb, e.injective.eq_iff]
  rw [ricciTensor_eq_orthonormal_trace g x (b i) (b j) (fun k => b (e k)) hbe]
  unfold ricciTraceOnFourFrame
  rw [← Equiv.sum_comp e (fun k => frameCurvature g b k i j k)]
  exact Finset.sum_congr rfl fun k _ => (rm04_eq_inner_riem g x _ _ _ _).trans (g.symm x _ _)

private theorem frameCurvature_scalar (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (x : M) (b : Idx → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∑ i, ricciTraceOnFourFrame (frameCurvature g b) i i = metricScalarAt g x := by
  let e := finCongr hdim
  have hbe (k l) : g.inner x (b (e k)) (b (e l)) = if k = l then 1 else 0 := by
    simp only [hb, e.injective.eq_iff]
  simp only [frameCurvature_ricci hdim g x b hb]
  rw [metricScalar_eq_scal, scalarCurv_eq_orthonormal_trace g x (fun k => b (e k)) hbe]
  exact (e.sum_comp (fun i => ricciTensor g x (b i) (b i))).symm

/-- The unnormalized Pfaffian of the actual Levi-Civita curvature matrix, evaluated
on an orthonormal four-frame, in the intrinsic norms of the original metric. -/
theorem eight_mul_frameCurvature_pfaffian (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (x : M) (b : Module.Basis Idx ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    8 * curvaturePfaffianOnFrame (frameCurvature g b) =
      riemannCurvatureNorm g x ^ 2 - 4 * normSq0S g x 2 (metricRicciAt g x) +
        metricScalarAt g x ^ 2 := by
  have hRm := metricRm04At_mem_algebraicCurvatureTensorSubmodule g x
  obtain ⟨hs₁,hs₂,_⟩ := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp hRm
  rw [eight_mul_curvaturePfaffianOnFrame (frameCurvature g b)
    (fun i j k l => hs₁ (b i) (b j) (b k) (b l)) (fun i j k l => hs₂ (b i) (b j) (b k) (b l))
    (fun i j k l => tensor04StandardAt_pair_swap_of_mem_algebraicCurvatureTensorSubmodule
      hRm (b i) (b j) (b k) (b l)),
    frameCurvature_scalar hdim g x b hb]
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [riemannCurvatureNorm, Real.sq_sqrt (normSq0S_nonneg ..),
    normSq0S_identity_eq_sum_sq g x 4 b hinv, normSq0S_identity_eq_sum_sq g x 2 b hinv,
    sum_quadruples, sum_pairs]
  have hR (i j k l : Idx) : component0S b (metricRm04At g x) (slotQuadruple.symm (((i,j),k),l)) =
      frameCurvature g b i j k l := by
    unfold component0S frameCurvature metricRm04StandardAt tensor04StandardAt
    congr 1
    funext a
    fin_cases a <;> rfl
  have hRic (i j : Idx) : component0S b (metricRicciAt g x) (slotPair.symm (i,j)) =
      ricciTraceOnFourFrame (frameCurvature g b) i j := by
    rw [frameCurvature_ricci hdim g x b hb, ← metricRicciAt_apply_eq_ricciTensor]
    unfold component0S
    congr 1
    funext a
    fin_cases a <;> rfl
  simp only [hR,hRic]

/-- The Euler density in dimension four, normalized by the universal factor
`(2π)⁻²` from Chern–Weil theory. -/
def eulerCurvatureDensity (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  (riemannCurvatureNorm g x ^ 2 - 4 * normSq0S g x 2 (metricRicciAt g x) +
    metricScalarAt g x ^ 2) / (32 * Real.pi ^ 2)

theorem normalized_frameCurvature_pfaffian (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M) (x : M) (b : Module.Basis Idx ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    curvaturePfaffianOnFrame (frameCurvature g b) / (2 * Real.pi) ^ 2 =
      eulerCurvatureDensity g x := by
  unfold eulerCurvatureDensity
  rw [← eight_mul_frameCurvature_pfaffian hdim g x b hb]
  ring

end DifferentialGeometry.FourManifold
