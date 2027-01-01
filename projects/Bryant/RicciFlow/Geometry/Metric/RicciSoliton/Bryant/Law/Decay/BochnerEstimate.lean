/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StabilityTrace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm

/-! # Estimates in the Bochner inequality used by Law

In a four-dimensional orthonormal frame the curvature reaction in the
steady stability equation is bounded by a universal multiple of
`|Rm| |h|²`. No sign of the curvature operator enters the calculation.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M}
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) (n := ∞) 2

private theorem abs_sum4_le {a : Fin 4 → ℝ} {b : ℝ} (ha : ∀ i, |a i| ≤ b) :
    |∑ i, a i| ≤ 4 * b := by
  calc
    _ ≤ ∑ i : Fin 4, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, b := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by simp

/-- Curvature reaction estimate for the differential equation in every orthonormal frame.
The dimensional constant here suffices for the qualitative exterior barrier. -/
theorem SteadyStabilityEquation.abs_rough_inner_le {p : C^∞⟮I₄, M; ℝ⟯} {h : TwoField}
    (hh : SteadyStabilityEquation g p h) (x : M) :
    |inner0S g x 2 (weightedRoughLaplacian0S g p h x) (h x)| ≤
      512 * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * normSq0S g x 2 (h x) := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hd : Module.finrank ℝ (TangentSpace I₄ x) = 4 := finrank_euclideanSpace_fin
  let b := e.reindex (finCongr hd)
  have hb (i j : Fin 4) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by simp [b, he]
  let B := Real.sqrt (normSq0S g x 2 (h x))
  let R := Real.sqrt (normSq0S g x 4 (metricRm04At g x))
  have hcomp (i j : Fin 4) : |h x (vec2 (b i) (b j))| ≤ B := by
    simpa [vec2, apply_ite, hb, Fin.prod_univ_two, B] using
      abs_apply_le_sqrt_normSq0S g x 2 b hb (h x) (vec2 (b i) (b j))
  have rcomp (i j k l : Fin 4) : |metricRm04StandardAt g x (b i) (b j) (b k) (b l)| ≤ R := by
    simpa [vec4, hb, Fin.prod_univ_succ, R] using abs_apply_le_sqrt_normSq0S g x 4 b hb
      (metricRm04At g x) (vec4 (b i) (b j) (b k) (b l))
  have hrough (i j : Fin 4) :
      |weightedRoughLaplacian0S g p h x (vec2 (b i) (b j))| ≤ 2 * (4 * (4 * (R * B))) := by
    rw [hh x b hb, abs_mul, abs_neg, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply abs_sum4_le
    intro k
    apply abs_sum4_le
    intro l
    rw [abs_mul]
    exact mul_le_mul (rcomp i k l j) (hcomp k l) (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [inner0S_two_eq_coord g x b _ (metricInverseInBasis_of_orthonormal g b hb)]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have H := abs_sum4_le fun i => abs_sum4_le fun j =>
    (abs_mul _ _).le.trans (mul_le_mul (hrough i j) (hcomp i j) (abs_nonneg _) (by
      dsimp only [R, B]; positivity))
  apply H.trans
  change 4 * (4 * (2 * (4 * (4 * (R * B))) * B)) ≤ 512 * R * normSq0S g x 2 (h x)
  rw [show (4 : ℝ) * (4 * (2 * (4 * (4 * (R * B))) * B)) = 512 * R * B ^ 2 by ring,
    show B ^ 2 = _ from Real.sq_sqrt (normSq0S_nonneg g x 2 (h x))]

end BryantBlueprint
