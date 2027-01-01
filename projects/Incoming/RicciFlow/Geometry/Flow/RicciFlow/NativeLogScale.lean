/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFiberTube

/-! # Dilation in logarithmic radius -/
noncomputable section
open scoped Topology NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open Filter Set

/-- The bounded convex potential controls the scalar displacement on
the preceding interval by its rise on the following interval. -/
def nativeLogScaleContract : Prop :=
  ∀ (a b da db ddb : ℝ → ℝ) (s t u B C d : ℝ), s < t → t < u → 0 < C →
    t - s = d * (u - t) →
    (∀ v ≤ u, HasDerivAt a (da v) v ∧ HasDerivAt b (db v) v ∧
      HasDerivAt db (ddb v) v ∧ b v ≤ B ∧ da v ^ 2 ≤ C * ddb v) →
    (a s - a t) ^ 2 ≤ C * d * (b u - b t)

private theorem right_slope {b db : ℝ → ℝ} {s u B : ℝ} (hs : s ≤ u)
    (hb : ∀ v ≤ u, HasDerivAt b (db v) v) (hB : ∀ v ≤ u, b v ≤ B)
    (hm : MonotoneOn db (Iic u)) : 0 ≤ db s ∧ db s * (u - s) ≤ b u - b s := by
  constructor
  · by_contra! hneg
    let D := (B + 1 - b s) / (-db s)
    have hp : 0 < D := div_pos (by linarith [hB s hs]) (neg_pos.mpr hneg)
    have hl : s - D < s := sub_lt_self _ hp
    obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope b db hl
      (fun x hx => (hb x (hx.2.trans hs)).continuousAt.continuousWithinAt)
      (fun x hx => hb x (hx.2.le.trans hs))
    have hle := hm (hv.2.le.trans hs) hs hv.2.le
    rw [he, sub_sub_cancel] at hle
    have hD : -db s * D = B + 1 - b s := mul_div_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
    linarith [(div_le_iff₀ hp).mp hle, hB _ (hl.le.trans hs)]
  · rcases hs.eq_or_lt with rfl | h
    · simp
    obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope b db h
      (fun x hx => (hb x hx.2).continuousAt.continuousWithinAt)
      (fun x hx => hb x hx.2.le)
    have hle := hm hs hv.2.le hv.1.le
    rw [he] at hle
    exact (le_div_iff₀ (sub_pos.mpr h)).mp hle

private theorem scale_square {a da db ddb : ℝ → ℝ} {s t C : ℝ} (hst : s < t)
    (h : ∀ v ≤ t, HasDerivAt a (da v) v ∧ HasDerivAt db (ddb v) v ∧
      da v ^ 2 ≤ C * ddb v) :
    (a s - a t) ^ 2 ≤ C * (t - s) * (db t - db s) := by
  let L := t - s
  let E := a t - a s
  let f := fun v => (L ^ 2 * C) * db v - (2 * L * E) * a v + E ^ 2 * v
  let g := fun v => (L ^ 2 * C) * ddb v - (2 * L * E) * da v + E ^ 2 * 1
  have hd (v) (hv : v ≤ t) : HasDerivAt f (g v) v :=
    (((h v hv).2.1.const_mul _).sub ((h v hv).1.const_mul _)).add
      ((hasDerivAt_id' v).const_mul _)
  obtain ⟨v, hv, he⟩ := exists_hasDerivAt_eq_slope f g hst
    (fun v hv => (hd v hv.2).continuousAt.continuousWithinAt)
    (fun v hv => hd v hv.2.le)
  have hz : 0 ≤ g v := by
    unfold g
    linarith only [sq_nonneg (L * da v - E),
      mul_le_mul_of_nonneg_left (h v hv.2.le).2.2 (sq_nonneg L)]
  rw [he] at hz
  have hle := (le_div_iff₀ (sub_pos.mpr hst)).mp hz
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hst)
  unfold f L E at hle
  linarith only [hle]

/-- Boundedness toward arbitrarily small radii fixes the sign of
the initial slope. Use the later secant to cancel the log length. -/
theorem native_log_scale : nativeLogScaleContract := by
  intro a b da db ddb s t u B C d hst htu hC hd h
  have hm : MonotoneOn db (Iic u) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ddb) (convex_Iic _)
      (fun v hv => (h v hv).2.2.1.continuousAt.continuousWithinAt)
      (fun v hv => (h v (mem_Iic.mp (interior_subset hv))).2.2.1.hasDerivWithinAt) ?_
    intro v hv
    have hle := (h v (mem_Iic.mp (interior_subset hv))).2.2.2.2
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hle) hC
  have hs := (right_slope (hst.trans htu).le (fun v hv => (h v hv).2.1)
    (fun v hv => (h v hv).2.2.2.1) hm).1
  have ht := (right_slope htu.le (fun v hv => (h v hv).2.1)
    (fun v hv => (h v hv).2.2.2.1) hm).2
  have hpos : 0 < d := pos_of_mul_pos_left (hd ▸ sub_pos.mpr hst) (sub_pos.mpr htu).le
  refine (scale_square (da := da) (db := db) (ddb := ddb) hst (fun v hv =>
    ⟨(h v (hv.trans htu.le)).1, (h v (hv.trans htu.le)).2.2.1,
      (h v (hv.trans htu.le)).2.2.2.2⟩)).trans ?_
  rw [hd]
  calc
    _ ≤ C * (d * (u - t)) * db t :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hs) (by rw [← hd]; positivity)
    _ = C * d * (db t * (u - t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_pos hC hpos).le

end DifferentialGeometry.PDE.RicciFlow
end
