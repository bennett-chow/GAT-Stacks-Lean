/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Deriv.OneSidedSign
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Positivity of the coefficient in the conformal scalar curvature formula

The Bryant flatness identity is only needed on the closed positive half-line.
The derivative of that identity at the tip is taken from the right.
-/

open Set Filter
open scoped Topology
noncomputable section

namespace BryantBlueprint

/-- A differentiable function meeting a barrier with strictly negative derivative at
every contact stays strictly below the barrier to the right of its initial contact. -/
theorem lt_of_negative_derivative_at_contacts {v : ℝ → ℝ} {k : ℝ}
    (hv : Differentiable ℝ v) (hzero : v 0 = k)
    (hcontact : ∀ x, 0 ≤ x → v x = k → deriv v x < 0) {z : ℝ} (hz : 0 < z) : v z < k := by
  have hle (b : ℝ) (hb : 0 ≤ b) : v b ≤ k := by
    let S := {x | v x ≤ k}
    have hclosed : IsClosed S := isClosed_le hv.continuous continuous_const
    apply ((hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (a := 0) (b := b) (by exact hzero.le) ?_) ⟨hb, le_rfl⟩
    rintro x ⟨hx, hxi⟩
    change ∀ᶠ y in 𝓝[>] x, v y ≤ k
    change v x ≤ k at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact Filter.mem_of_superset
        ((hv.continuous.continuousAt.eventually_lt continuousAt_const hlt).filter_mono
          nhdsWithin_le_nhds) (fun y (hy : v y < k) => hy.le)
    · filter_upwards [((hv x).hasDerivAt.eventually_lt_nhdsGT
        (hcontact x hxi.1 heq))] with y hy using (hy.trans_le heq.le).le
  apply lt_of_le_of_ne (hle z hz.le)
  intro heq
  have hm : IsLocalMax v z := by
    filter_upwards [lt_mem_nhds hz] with y hy using (hle y hy.le).trans_eq heq.symm
  exact (ne_of_lt (hcontact z hz.le heq)) (hm.hasDerivAt_eq_zero (hv z).hasDerivAt)

/-- Tip values implied by the flatness equation. Its derivative is compared only on
the half-line on which the geometry gives the equation. -/
theorem conformal_tip_jet {B v : ℝ → ℝ}
    (hB0 : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0)
    (hv : DifferentiableAt ℝ v 0) (hv' : DifferentiableAt ℝ (deriv v) 0)
    (hflat : ∀ z, 0 ≤ z →
      6 * (1 - B z) * (deriv v z + v z ^ 2) = B z * (1 - 6 * v z)) :
    v 0 = 1 / 6 ∧ deriv v 0 = -(1 / 108) := by
  have hzero := hflat 0 le_rfl
  rw [hB0] at hzero
  have hv0 : v 0 = 1 / 6 := by linarith
  refine ⟨hv0, ?_⟩
  have hl := (((hB'.const_sub 1).const_mul 6).mul
    (hv'.hasDerivAt.add (hv.hasDerivAt.pow 2))).hasDerivWithinAt (s := Ici 0)
  have hr := (hB'.mul ((hv.hasDerivAt.const_mul 6).const_sub 1)).hasDerivWithinAt (s := Ici 0)
  have he := (hr.congr_of_mem hflat (show (0 : ℝ) ∈ Ici 0 by simp)).derivWithin
    (uniqueDiffWithinAt_Ici 0)
  have he' := hl.derivWithin (uniqueDiffWithinAt_Ici 0)
  have eq := he'.symm.trans he
  rw [hB0, hv0] at eq
  norm_num at eq
  rw [hv0] at eq
  linarith

/-- The coefficient of the scalar defect is positive, including at the Bryant tip. -/
theorem conformal_coefficient_pos {B v : ℝ → ℝ}
    (hB0 : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0)
    (hB : ∀ z, 0 < z → B z < 1)
    (hv : Differentiable ℝ v) (hv' : DifferentiableAt ℝ (deriv v) 0)
    (hflat : ∀ z, 0 ≤ z →
      6 * (1 - B z) * (deriv v z + v z ^ 2) = B z * (1 - 6 * v z))
    {z : ℝ} (hz : 0 ≤ z) : 0 < 1 - 6 * v z + 6 * (deriv v z + v z ^ 2) := by
  obtain ⟨hv0, hv0'⟩ := conformal_tip_jet hB0 hB' (hv 0) hv' hflat
  rcases hz.eq_or_lt with rfl | hz
  · rw [hv0, hv0']
    norm_num
  have hlt : v z < 1 / 6 := by
    apply lt_of_negative_derivative_at_contacts hv hv0 _ hz
    intro x hx heq
    rcases hx.eq_or_lt with rfl | hx
    · linarith
    have h := hflat x hx.le
    rw [heq] at h
    norm_num at h
    have hsum := h.resolve_left (sub_ne_zero.mpr (hB x hx).ne')
    linarith
  have hid : (1 - B z) * (1 - 6 * v z + 6 * (deriv v z + v z ^ 2)) = 1 - 6 * v z := by
    linarith only [hflat z hz.le]
  exact pos_of_mul_pos_right (hid.symm ▸ (by linarith : 0 < 1 - 6 * v z))
    (sub_nonneg.mpr (hB z hz).le)

end BryantBlueprint
