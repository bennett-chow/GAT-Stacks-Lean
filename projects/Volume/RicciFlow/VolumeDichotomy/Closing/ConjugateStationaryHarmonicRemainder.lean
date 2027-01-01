/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.DivergenceOperator
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Subtracting the genuine Poisson lift leaves the same bounded harmonic remainder -/

noncomputable section
open Set Filter DeGiorgi DifferentialGeometry.Analysis
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Equality of the actual divergence operators cancels the forcing without
changing the coefficient or the evaluation point. -/
theorem divergence_sub_eq_zero_of_same_source
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u v : V → ℝ} {x : V}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (same : (∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField u y) i) x
        (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, fderiv ℝ
        (fun y => matMulE (a y) (smoothGradField v y) i) x
        (EuclideanSpace.single i 1)) :
    (∑ i : Fin d, fderiv ℝ
      (fun y => matMulE (a y) (smoothGradField (u - v) y) i) x
      (EuclideanSpace.single i 1)) = 0 := by
  have linear := divergence_matMulE_smoothGradField_add_smul ha hu hv (-1)
  have form : (fun z => u z + (-1) * v z) = u - v := by
    funext z
    simp only [neg_one_mul, Pi.sub_apply, sub_eq_add_neg]
  rw [form, same] at linear
  simpa only [neg_one_mul, add_neg_cancel] using linear

/-- Subtracting a smooth local lift preserves an already established local
bound for the actual field; no bound for that field is inferred from its trace
identity alone. -/
theorem locally_bounded_sub_continuousOn {U : Set V} {u v : V → ℝ}
    (hv : ContinuousOn v U)
    (hu : ∀ K, IsCompact K → K ⊆ U → ∃ B, ∀ x ∈ K, ‖u x‖ ≤ B) :
    ∀ K, IsCompact K → K ⊆ U → ∃ B, ∀ x ∈ K, ‖(u - v) x‖ ≤ B := by
  intro K hK hKU
  obtain ⟨Bu, hBu⟩ := hu K hK hKU
  obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn (hv.mono hKU)
  refine ⟨Bu + Bv, ?_⟩
  intro x hx
  exact (norm_sub_le (u x) (v x)).trans (add_le_add (hBu x hx) (hBv x hx))

end RicciFlow.VolumeDichotomy.Closing
