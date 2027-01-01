/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.EuclideanPacking
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Quantitative escape from a finite-dimensional subspace

The ambient inner-product space need not be finite dimensional. This is
the packing step used to extend the orthonormal system in Bamler III,
`Lem_Eucl_vs_covering`.
-/

set_option autoImplicit false
noncomputable section

namespace Submodule

/-- Too many bounded separated vectors cannot all lie in a thin tube about
a fixed finite-dimensional subspace. The quantitative lower bound on the
orthogonal component is independent of the ambient dimension. -/
theorem exists_norm_sub_projection_ge_of_card_lt
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] {v : ι → V} {A ℓ : ℝ}
    (hA : 0 < A) (hℓ : 0 < ℓ) (hv : ∀ i, ‖v i‖ ≤ A)
    (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ Module.finrank ℝ W) < Fintype.card ι) :
    ∃ i, ℓ / 4 ≤ ‖v i - (W.orthogonalProjectionOnto (v i) : V)‖ := by
  by_contra hnone
  push Not at hnone
  let w := fun i => W.orthogonalProjectionOnto (v i)
  have hw (i : ι) : ‖w i‖ ≤ A := (W.norm_orthogonalProjectionOnto_apply_le (v i)).trans (hv i)
  have hsep' : Pairwise (fun i j => ℓ / 2 ≤ dist (w i) (w j)) := by
    intro i j hij
    have htri := dist_triangle (v i) (w i : V) (v j)
    have htri' := dist_triangle (w i : V) (w j : V) (v j)
    have hi : dist (v i) (w i : V) < ℓ / 4 := by
      simpa only [dist_eq_norm] using hnone i
    have hj : dist (w j : V) (v j) < ℓ / 4 := by
      simpa only [dist_comm, dist_eq_norm] using hnone j
    change ℓ / 2 ≤ dist (w i : V) (w j : V)
    linarith only [hsep hij, htri, htri', hi, hj]
  have hh := Metric.card_le_ceil_of_norm_le_of_separated hA (half_pos hℓ) hw hsep'
  have he : 8 * A / (ℓ / 2) + 1 = 16 * A / ℓ + 1 := by ring
  rw [he] at hh
  exact (not_le_of_gt hcard) hh

end Submodule
