/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated

/-!
# Coordinate derivatives at finite regularity

These results retain finite differentiability on the actual open chart domain
and the norms of the existing coordinate basis. They supply a finite-calculus
input to the evolving generator estimate; no generator or heat kernel is built here.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn`
from `norm_iteratedFDerivWithin_partialDeriv_le` in
`Analysis/Calculus/PartialDerivative/Iterated.lean`. Changes: smoothness of class `C^∞` is weakened
to class `C^(m+1)`.
-/

set_option autoImplicit false

noncomputable section
open Set
open scoped ContDiff
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A coordinate derivative loses one finite differentiability order on an open set. -/
theorem contDiffOn_partialDeriv_of_isOpen
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (m : ℕ)
    (hu : ContDiffOn ℝ (m + 1) u s) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ m (partialDeriv i u) s := by
  have hf : ContDiffOn ℝ m (fderiv ℝ u) s := hu.fderiv_of_isOpen hs (by simp)
  exact hf.clm_apply contDiffOn_const

/-- A finite-order jet of an actual coordinate derivative is bounded by the next
jet of the input, with the norm of the actual coordinate basis vector. -/
theorem norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (m : ℕ)
    (hu : ContDiffOn ℝ (m + 1) u s) (i : Fin (Module.finrank ℝ E))
    {x : E} (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (partialDeriv i u) s x‖ ≤
      ‖chartModelBasis E i‖ * ‖iteratedFDerivWithin ℝ (m + 1) u s x‖ := by
  rw [iteratedFDerivWithin_congr (partialDeriv_eqOn_fderivWithin_apply hs i) hx m]
  have hf : ContDiffOn ℝ m (fderivWithin ℝ u s) s :=
    hu.fderivWithin hs.uniqueDiffOn (by simp)
  have h := norm_iteratedFDerivWithin_clm_apply_const
    (f := fderivWithin ℝ u s) (c := chartModelBasis E i) (n := m) (N := m)
    (hf.contDiffWithinAt hx) hs.uniqueDiffOn hx (by rfl)
  have heq : ‖iteratedFDerivWithin ℝ m (fderivWithin ℝ u s) s x‖ =
      ‖iteratedFDerivWithin ℝ (m + 1) u s x‖ :=
    norm_iteratedFDerivWithin_fderivWithin hs.uniqueDiffOn hx
  rwa [heq] at h

/-- Two actual coordinate derivatives lose exactly two finite input orders and
retain both coordinate-basis norms. No smoothness of all orders is required. -/
theorem norm_iteratedFDerivWithin_two_partialDeriv_le_of_contDiffOn
    {u : E → ℝ} {s : Set E} (hs : IsOpen s) (m : ℕ)
    (hu : ContDiffOn ℝ (m + 2) u s) (i j : Fin (Module.finrank ℝ E))
    {x : E} (hx : x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (partialDeriv i (partialDeriv j u)) s x‖ ≤
      (‖chartModelBasis E i‖ * ‖chartModelBasis E j‖) *
        ‖iteratedFDerivWithin ℝ (m + 2) u s x‖ := by
  have hj : ContDiffOn ℝ (m + 1) (partialDeriv j u) s := by
    apply contDiffOn_partialDeriv_of_isOpen hs (m + 1)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
      using hu
  calc
    _ ≤ ‖chartModelBasis E i‖ *
      ‖iteratedFDerivWithin ℝ (m + 1) (partialDeriv j u) s x‖ :=
        norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn hs m hj i hx
    _ ≤ ‖chartModelBasis E i‖ *
      (‖chartModelBasis E j‖ * ‖iteratedFDerivWithin ℝ ((m + 1) + 1) u s x‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn hs (m + 1) _ j hx
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
          using hu
    _ = _ := by simp only [mul_assoc]

end DifferentialGeometry.Analysis.Calculus
