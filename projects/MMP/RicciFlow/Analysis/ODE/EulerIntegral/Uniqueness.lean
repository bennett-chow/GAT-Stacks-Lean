/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Local
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniqueness from the regular singular endpoint

The endpoint hypothesis is one-sided continuity with value zero. Equations use
actual derivatives on the open positive interval; the far endpoint is excluded.
-/

noncomputable section
open Set
open scoped Topology

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- No nonzero homogeneous mode with nonnegative exponent can be continuous
with value zero at the left endpoint. Completeness is not needed for uniqueness. -/
theorem eq_zero_of_hasDerivAt_euler {l d : ℝ} (hl : 0 ≤ l) {Z : ℝ → E}
    (hZ : ContinuousWithinAt Z (Ico 0 d) 0) (hZ0 : Z 0 = 0)
    (hd : ∀ s ∈ Ioo 0 d, HasDerivAt Z ((-l / s) • Z s) s) :
    EqOn Z 0 (Ico 0 d) := by
  intro s hs
  by_cases hs0 : s = 0
  · simpa [hs0] using hZ0
  have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hpos : 0 < d := hspos.trans hs.2
  let W : ℝ → E := fun t => t ^ l • Z t
  have hW : ∀ t ∈ Ioo 0 d, HasDerivAt W 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have h := (Real.hasDerivAt_rpow_const (p := l) (Or.inl ht0)).smul (hd t ht)
    apply h.congr_deriv
    rw [Real.rpow_sub_one ht0, smul_smul, ← add_smul]
    have he : t ^ l * (-l / t) + l * (t ^ l / t) = 0 := by ring
    rw [he, zero_smul]
  have hc : ∀ t ∈ Ioo 0 d, W t = W s := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 d).isPreconnected
      (fun x hx => (hW x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hW x hx).deriv) ht ⟨hspos, hs.2⟩
  have hcont : ContinuousWithinAt W (Ioo 0 d) 0 :=
    (Real.continuous_rpow_const hl).continuousAt.continuousWithinAt.smul
      (hZ.mono Ioo_subset_Ico_self)
  have hlim : W 0 = W s := hcont.eq_const_of_mem_closure
    (by rw [closure_Ioo hpos.ne]; exact ⟨le_rfl, hpos.le⟩) hc
  have hz : s ^ l • Z s = 0 := by simpa [W, hZ0] using hlim.symm
  exact (smul_eq_zero.mp hz).resolve_left (ne_of_gt (Real.rpow_pos_of_pos hspos l))

/-- Two solutions with the same forcing and the same continuous endpoint value agree
on the half-open interval. No condition at the right endpoint is inferred. -/
theorem eqOn_of_hasDerivAt_euler {l d : ℝ} (hl : 0 ≤ l) {Y Z F : ℝ → E}
    (hY : ContinuousWithinAt Y (Ico 0 d) 0) (hZ : ContinuousWithinAt Z (Ico 0 d) 0)
    (h0 : Y 0 = Z 0)
    (hYd : ∀ s ∈ Ioo 0 d, HasDerivAt Y ((-l / s) • Y s + F s) s)
    (hZd : ∀ s ∈ Ioo 0 d, HasDerivAt Z ((-l / s) • Z s + F s) s) :
    EqOn Y Z (Ico 0 d) := by
  have he : EqOn (Y - Z) 0 (Ico 0 d) := eq_zero_of_hasDerivAt_euler hl
    (hY.sub hZ) (by simp [h0]) (fun s hs => by
      convert (hYd s hs).sub (hZd s hs) using 1
      simp only [Pi.sub_apply, smul_sub]
      abel)
  intro s hs
  exact sub_eq_zero.mp (he hs)

/-- A genuine solution with zero continuous endpoint equals the canonical
Euler primitive. Continuity of the forcing is needed only on the original interval. -/
theorem eq_primitive_of_hasDerivAt [CompleteSpace E] {l d : ℝ} (hl : 0 ≤ l)
    (hd : 0 < d) {Y F : ℝ → E} (hF : ContinuousOn F (Icc 0 d))
    (hY : ContinuousWithinAt Y (Ico 0 d) 0) (hY0 : Y 0 = 0)
    (hYd : ∀ s ∈ Ioo 0 d, HasDerivAt Y ((-l / s) • Y s + F s) s) :
    EqOn Y (primitive l F) (Ico 0 d) := by
  apply eqOn_of_hasDerivAt_euler hl hY
    (((continuousOn_primitive_Icc hl le_rfl hd.le hF) 0 ⟨le_rfl, hd.le⟩).mono
      Ico_subset_Icc_self) (by simpa [primitive_zero] using hY0) hYd
  intro s hs
  apply (hasDerivAt_primitive_Icc hl le_rfl hd.le hF hs).congr_deriv
  rw [primitive, smul_smul]
  have he : (-l / s) * s = -l := by field_simp [ne_of_gt hs.1]
  rw [he, neg_smul]
  abel

end EulerIntegral
