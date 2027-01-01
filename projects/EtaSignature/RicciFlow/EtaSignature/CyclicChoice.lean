/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.CyclicEvaluation

/-! # Valid changes of cyclic certificate and enumeration choices -/

namespace RicciFlow.EtaSignature

open FiniteCyclicSubgroups IndexTheory.SphericalCotangentDefect
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Interchange the two oriented real two-planes; the four-dimensional sign is positive. -/
def orientedPlaneSwap : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

theorem orientedPlaneSwap_orthogonal : orientedPlaneSwapᵀ * orientedPlaneSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [orientedPlaneSwap, Matrix.mul_apply, Fin.sum_univ_four]

theorem orientedPlaneSwap_positive : orientedPlaneSwap.det = 1 := by
  norm_num [orientedPlaneSwap, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.det_fin_three, Fin.succAbove]

private theorem torusMatrix_swap (z w : Circle) :
    torusMatrix z w = orientedPlaneSwap * torusMatrix w z * orientedPlaneSwapᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusMatrix, orientedPlaneSwap, Matrix.mul_apply, Fin.sum_univ_four]

private theorem lensAction_swap_matrix (d : ℕ) [NeZero d] (q : (ZMod d)ˣ) :
    standardMatrix (lensAction d q
      (Multiplicative.ofAdd (q⁻¹ : (ZMod d)ˣ).val)).toLinearEquiv.toLinearMap =
      orientedPlaneSwap * standardMatrix (lensAction d (q⁻¹ : (ZMod d)ˣ)
        (Multiplicative.ofAdd 1)).toLinearEquiv.toLinearMap * orientedPlaneSwapᵀ := by
  change standardMatrix (torusIsometry (ZMod.toCircle (q⁻¹ : (ZMod d)ˣ).val)
    (ZMod.toCircle (q.val * (q⁻¹ : (ZMod d)ˣ).val))).toLinearEquiv.toLinearMap =
    orientedPlaneSwap * standardMatrix (torusIsometry (ZMod.toCircle (1 : ZMod d))
      (ZMod.toCircle ((q⁻¹ : (ZMod d)ˣ).val * 1))).toLinearEquiv.toLinearMap *
        orientedPlaneSwapᵀ
  simp only [Units.mul_inv, mul_one, standardMatrix_torusIsometry]
  exact torusMatrix_swap _ _

namespace CyclicRestrictionCertificate

variable {G : Type*} [Group G] {ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)} {H : Subgroup G}
  {d : ℕ} [NeZero d] {q : (ZMod d)ˣ}

/-- Swap the two oriented planes and renormalize the generator by `q⁻¹`.
Changing only the normalized generator would not give this matrix equation. -/
noncomputable def swapPlanes (c : CyclicRestrictionCertificate ρ H d q) :
    CyclicRestrictionCertificate ρ H d q⁻¹ where
  equiv := (LinearEquiv.smulOfUnit (M := ZMod d) q⁻¹).toAddEquiv.toMultiplicative.trans c.equiv
  frame := c.frame * orientedPlaneSwap
  orthogonal := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.frameᵀ c.frame, c.orthogonal, Matrix.one_mul,
      orientedPlaneSwap_orthogonal]
  positive := by rw [Matrix.det_mul, c.positive, orientedPlaneSwap_positive, one_mul]
  generator_eq := by
    change standardMatrix (ρ (c.equiv
      (Multiplicative.ofAdd ((q⁻¹ : (ZMod d)ˣ).val * 1)))).toLinearEquiv.toLinearMap = _
    rw [mul_one, c.matrix_eq]
    rw [lensAction_swap_matrix, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- A negative-determinant frame cannot be the frame of an oriented certificate. -/
theorem frame_det_ne_neg_one (c : CyclicRestrictionCertificate ρ H d q) :
    c.frame.det ≠ -1 := by rw [c.positive]; norm_num

/-- Changing the generator by a unit gives weights `(u,q*u)` in the same frame. -/
theorem changed_generator_matrix (c : CyclicRestrictionCertificate ρ H d q)
    (u : (ZMod d)ˣ) :
    standardMatrix (ρ (c.equiv (Multiplicative.ofAdd u.val))).toLinearEquiv.toLinearMap =
      c.frame * standardMatrix (torusIsometry (ZMod.toCircle u.val)
        (ZMod.toCircle (q.val * u.val))).toLinearEquiv.toLinearMap * c.frameᵀ :=
  c.matrix_eq (Multiplicative.ofAdd u.val)

/-- After the unit change, normalizing the first weight by `u⁻¹` restores
`(1,q)` and the actual certified generator matrix, with the same positive frame. -/
theorem renormalized_generator_matrix (c : CyclicRestrictionCertificate ρ H d q)
    (u : (ZMod d)ˣ) :
    standardMatrix (ρ (c.equiv
      (Multiplicative.ofAdd ((u⁻¹ : (ZMod d)ˣ).val * u.val)))).toLinearEquiv.toLinearMap =
      c.frame * standardMatrix (torusIsometry
        (ZMod.toCircle ((u⁻¹ : (ZMod d)ˣ).val * u.val))
        (ZMod.toCircle ((u⁻¹ : (ZMod d)ˣ).val * (q.val * u.val)))).toLinearEquiv.toLinearMap *
          c.frameᵀ := by
  have hratio : (u⁻¹ : (ZMod d)ˣ).val * (q.val * u.val) = q.val := by
    rw [mul_comm q.val u.val, ← mul_assoc, Units.inv_mul, one_mul]
  simp only [Units.inv_mul, hratio]
  simpa only [Units.val_one, mul_one] using c.changed_generator_matrix 1

end CyclicRestrictionCertificate

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Any ordering of the complete, deduplicated carrier list gives the canonical value. -/
theorem rationalEta_eq_list (q : CyclicWeights G)
    (l : List {s // s ∈ cyclicCarriers G})
    (hl : l.Perm (cyclicCarriers G).attach.toList) :
    rationalEta q = -4 / Fintype.card G *
      (l.map fun s => DedekindSum.primitiveSumRat
        ((q s.val s.property).val.val : ℤ) s.val.card).sum := by
  rw [(hl.map _).sum_eq, Finset.sum_map_toList]
  rfl

/-- The executable weight assignment with each ordered pair of planes interchanged. -/
def inverseCyclicWeights (q : CyclicWeights G) : CyclicWeights G := fun s hs => (q s hs)⁻¹

/-- Plane interchange constructs another valid family for the same actual action. -/
noncomputable def CyclicCertificates.swapPlanes {ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)}
    {q : CyclicWeights G} (c : CyclicCertificates ρ q) :
    CyclicCertificates ρ (inverseCyclicWeights q) := by
  intro s hs
  have : NeZero s.card := ⟨(card_pos s hs).ne'⟩
  exact (c s hs).swapPlanes

/-- Valid plane interchange preserves the rational answer by intrinsic matrix correctness. -/
theorem rationalEta_swapPlanes (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (q : CyclicWeights G) (c : CyclicCertificates ρ q) :
    rationalEta q = rationalEta (inverseCyclicWeights q) :=
  rationalEta_choice_independent ρ q _ c c.swapPlanes

end RicciFlow.EtaSignature
