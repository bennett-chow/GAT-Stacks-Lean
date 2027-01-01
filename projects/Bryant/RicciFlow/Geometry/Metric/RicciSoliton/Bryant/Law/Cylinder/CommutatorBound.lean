/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.SteadyCommutator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CurvatureSlotBounds

/-! # Pointwise bound for the steady weighted commutator

The contraction is estimated with both tensor norms taken in the given metric.
Its constant depends only on the covariant rank, so it applies uniformly to
families of corrected tensors on moving annuli. -/

noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

private theorem sum_abs_bound {k : ℕ} (f : Fin k → ℝ) {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ k * B := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp))

/-- A rank-dependent pointwise Hilbert--Schmidt estimate for the commutator,
including rank zero, for which the steady scalar commutator is zero. -/
theorem steady_weighted_commutator_bound (hs : gradientRicciSoliton g p 0)
    {k : ℕ} (A : Field k) (x : M) :
    let D := metricNabla0S g A
    √(normSq0S g x (k+1) (weightedRoughLaplacian0S g p D x -
      metricNabla0S g (weightedRoughField g p A) x)) ≤
      (√(Fintype.card (Fin (k+1) → Fin 4) : ℝ) * (8*k)) *
        √(normSq0S g x 4 (metricRm04 g x)) * √(normSq0S g x (k+1) (D x)) := by
  let D := metricNabla0S g A
  let U := √(normSq0S g x (k+1) (D x))
  let R := √(normSq0S g x 4 (metricRm04 g x))
  let B := 2 * (4 * (k * (U*R)))
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  let E := weightedRoughLaplacian0S g p D x - metricNabla0S g (weightedRoughField g p A) x
  have hb (σ : Fin (k+1) → Fin 4) : |component0S e E σ| ≤ B := by
    let τ := Fin.tail σ
    have hσ : (fun i => e (σ i)) = Fin.cons (e (σ 0)) (fun i => e (τ i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    change |E (fun i => e (σ i))| ≤ B
    rw [hσ]
    change |weightedRoughLaplacian0S g p D x _ -
      metricNabla0S g (weightedRoughField g p A) x _| ≤ B
    rw [steady_weighted_commutator hs A x e he, abs_mul]
    change |(-2:ℝ)| * _ ≤ 2 * (4 * (k * (U*R)))
    rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_abs_bound
    intro i
    apply sum_abs_bound
    intro j
    let Z := riemannOp (LeviCivita g) x (e i) (e (σ 0)) (e (τ j))
    have hz := riemann_frame_length_le g x e he i (σ 0) (τ j)
    have hj := abs_apply_frame_update_le g x e he (D x) (Fin.cons i τ) j.succ Z
    have htuple : (fun n : Fin (k+1) => e ((Fin.cons i τ : Fin (k+1) → Fin 4) n)) =
        Fin.cons (e i) (fun n => e (τ n)) := by
      funext n
      cases n using Fin.cases <;> rfl
    rw [htuple, ← Fin.cons_update] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
  apply (sqrt_normSq0S_le_card_of_component_bound g x (k+1) e
    (metricInverseInBasis_of_orthonormal g e he) E B (by dsimp [B,U,R]; positivity) hb).trans_eq
  dsimp only [B,U,R,D]
  ring

end BryantLaw
