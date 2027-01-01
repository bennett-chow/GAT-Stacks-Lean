/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! # Intrinsic curvature reaction bound for covariant two-tensors -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A curvature contraction in the Hessian heat equation is bounded by the
actual curvature norm and Hessian square. No curvature symmetries are needed. -/
theorem curvature_reaction_inner_le_dimension_four
    (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (R : Tensor0SSpace (𝕜 := ℝ) (I := I) 4 x)
    (P A : Tensor0SSpace (𝕜 := ℝ) (I := I) 2 x) {B : ℝ}
    (hR : Real.sqrt (normSq0S g x 4 R) ≤ B)
    (hP : ∀ i j : Fin n, P (vec2 (basis i) (basis j)) =
      -2 * ∑ e : Fin n, ∑ d : Fin n,
        R (vec4 (basis e) (basis i) (basis d) (basis j)) * A (vec2 (basis e) (basis d))) :
    inner0S g x 2 P A ≤ 2 * (n : ℝ) ^ 4 * B * normSq0S g x 2 A := by
  classical
  let Q := normSq0S g x 2 A
  have hQ : 0 ≤ Q := normSq0S_nonneg g x 2 A
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans hR
  have hinv := metricInverseInBasis_identity_of_orthonormal g basis horth
  have hAcomp (i j : Fin n) : |A (vec2 (basis i) (basis j))| ≤ Real.sqrt Q := by
    have h := abs_component0S_le_sqrt_normSq0S g basis hinv A ![i, j]
    have hs : (fun r : Fin 2 => basis (![i, j] r)) = vec2 (basis i) (basis j) := by
      funext r
      fin_cases r <;> rfl
    simpa only [component0S, hs] using h
  have hRcomp (e i d j : Fin n) : |R (vec4 (basis e) (basis i) (basis d) (basis j))| ≤ B := by
    have h := abs_component0S_le_sqrt_normSq0S g basis hinv R ![e, i, d, j]
    have hs : (fun r : Fin 4 => basis (![e, i, d, j] r)) =
        vec4 (basis e) (basis i) (basis d) (basis j) := by
      funext r
      fin_cases r <;> rfl
    have hb : |R (vec4 (basis e) (basis i) (basis d) (basis j))| ≤
        Real.sqrt (normSq0S g x 4 R) := by
      simpa only [component0S, hs] using h
    exact hb.trans hR
  have hterm (e i d j : Fin n) :
      -2 * (R (vec4 (basis e) (basis i) (basis d) (basis j)) *
        A (vec2 (basis e) (basis d))) * A (vec2 (basis i) (basis j)) ≤ 2 * B * Q := by
    let r := R (vec4 (basis e) (basis i) (basis d) (basis j))
    let u := A (vec2 (basis e) (basis d))
    let v := A (vec2 (basis i) (basis j))
    have hprod : |u| * |v| ≤ Q := by
      calc
        _ ≤ Real.sqrt Q * Real.sqrt Q :=
          mul_le_mul (hAcomp e d) (hAcomp i j) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = Q := Real.mul_self_sqrt hQ
    calc
      -2 * (r * u) * v ≤ |-2 * (r * u) * v| := le_abs_self _
      _ = 2 * |r| * (|u| * |v|) := by simp only [abs_mul]; norm_num; ring
      _ ≤ 2 * B * Q := mul_le_mul
        (mul_le_mul_of_nonneg_left (hRcomp e i d j) (by norm_num)) hprod
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by norm_num) hB)
  have hpair (i j : Fin n) :
      P (vec2 (basis i) (basis j)) * A (vec2 (basis i) (basis j)) ≤
        2 * (n : ℝ) ^ 2 * B * Q := by
    rw [hP]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc
      _ ≤ ∑ e : Fin n, ∑ d : Fin n, 2 * B * Q :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => hterm e i d j
      _ = _ := by simp; ring
  rw [inner0S_eq_coord g x 2 basis _ hinv, coordInner0S_identity_eq_sum]
  have hs (slots : Fin 2 → Fin n) :
      (fun r => basis (slots r)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
    funext r
    fin_cases r <;> rfl
  simp only [tensor0SComponent, hs]
  calc
    _ ≤ ∑ _ : Fin 2 → Fin n, 2 * (n : ℝ) ^ 2 * B * Q :=
      Finset.sum_le_sum fun slots _ => hpair (slots 0) (slots 1)
    _ = _ := by simp [Q]; ring

end RicciFlow.Geometry.Operator
