/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# Continuous coordinates close to a map with additive distance error

These estimates regularize discontinuous choices of source points made
through a Gromov–Hausdorff approximation, inside a Euclidean chart.
-/

noncomputable section

open Set Metric WithLp
open scoped NNReal

namespace Metric

/-- The infimum of lower cones repairs a scalar Lipschitz bound with
uniform additive error, without any regularity of the starting function. -/
theorem exists_lipschitz_scalar_of_coarse_bound {X : Type*} [PseudoMetricSpace X]
    (u : X → ℝ) (K : ℝ≥0) {a : ℝ} (hu : ∀ x y, u x ≤ u y + K * dist x y + a) :
    ∃ v : X → ℝ, LipschitzWith K v ∧ ∀ x, |v x - u x| ≤ a := by
  let v := fun x : X => ⨅ y : X, u y + K * dist x y
  have hbounded (x : X) : BddBelow (range fun y => u y + K * dist x y) := by
    refine ⟨u x - a, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [hu x y]
  have hle (x y : X) : v x ≤ u y + K * dist x y := ciInf_le (hbounded x) y
  refine ⟨v, ?_, ?_⟩
  · apply LipschitzWith.of_le_add_mul K
    intro x y
    let : Nonempty X := ⟨x⟩
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro z
    rw [sub_le_iff_le_add]
    have hh := mul_le_mul_of_nonneg_left (dist_triangle x y z) K.coe_nonneg
    linarith [hle x z]
  · intro x
    let : Nonempty X := ⟨x⟩
    have hlo : u x - a ≤ v x := by
      apply le_ciInf
      intro y
      linarith [hu x y]
    have hhi : v x ≤ u x := by simpa using hle x x
    have ha : 0 ≤ a := by simpa using hu x x
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A Euclidean-valued map with an additive Lipschitz error admits a
continuous approximation. The uniform error is at most √n times the scalar
additive error. The source may be an arbitrary pseudometric space. -/
theorem exists_continuous_euclidean_of_coarse_bound {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (u : X → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0) {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ x y, dist (u x) (u y) ≤ K * dist x y + a) :
    ∃ v : X → EuclideanSpace ℝ (Fin n), Continuous v ∧
      ∀ x, dist (v x) (u x) ≤ Real.sqrt n * a := by
  have hbound (j : Fin n) (x y : X) : u x j ≤ u y j + K * dist x y + a := by
    have h := (PiLp.dist_apply_le (u x) (u y) j).trans (hu x y)
    rw [Real.dist_eq] at h
    linarith [(abs_le.mp h).2]
  choose v hv he using fun j => exists_lipschitz_scalar_of_coarse_bound
    (fun x => u x j) K (hbound j)
  refine ⟨fun x => toLp 2 (fun j => v j x), ?_, ?_⟩
  · exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun j => (hv j).continuous)
  · intro x
    rw [EuclideanSpace.dist_eq]
    calc
      _ ≤ Real.sqrt (∑ _j : Fin n, a ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ dist_nonneg ha).mpr (he j x))
      _ = Real.sqrt n * a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq ha]

end Metric
