/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import RicciFlow.Analysis.Elliptic.AffineTimeChart
import RicciFlow.Analysis.Elliptic.AffineLeviMatrix

/-! # Two volume comparisons along a single affine segment

The left endpoint may be degenerate. Every intermediate matrix dominates
the appropriate fraction of the right endpoint. It is also bounded above
by twice the midpoint, since the complementary matrix is semipositive.
-/

open Set Real Matrix MeasureTheory MeasureTheory.RegularMassChart
open scoped ContDiff MatrixOrder ComplexOrder

namespace MMPCheck

variable {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}

private theorem central_coefficient_mono (hp : P.PosDef) (hq : Q.PosDef) (le : P ≤ Q) :
    P.topCoefficient ≤ Q.topCoefficient := by
  have det := (log_le_log_iff (Complex.lt_def.mp hp.det_pos).1
    (Complex.lt_def.mp hq.det_pos).1).mp (hp.log_volume_mono hq le)
  exact mul_le_mul_of_nonneg_left det (Nat.cast_nonneg _)

private theorem central_coefficient_smul (s : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (s • A).topCoefficient = s ^ n * A.topCoefficient := by
  simp only [topCoefficient, det_smul_of_tower, Complex.real_smul, Complex.re_ofReal_mul,
    Fintype.card_fin]
  ring

private theorem central_weights (hp : P.PosSemidef) (hq : Q.PosDef) {a : ℝ}
    (ha : 0 < a) (one : a ≤ 1) :
    let V := (1 - a) • P + a • Q
    let W := ((1 : ℝ) - 1 / 2) • P + ((1 : ℝ) / 2) • Q
    a ^ n * Q.topCoefficient ≤ V.topCoefficient ∧
      V.topCoefficient ≤ (2 : ℝ) ^ n * W.topCoefficient := by
  intro V W
  have left := hp.smul (sub_nonneg.mpr one)
  have right := hq.smul ha
  have mid : W.PosDef := PosDef.posSemidef_add
    (hp.smul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)) (hq.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have pv : V.PosDef := PosDef.posSemidef_add left right
  constructor
  · rw [← central_coefficient_smul]
    exact central_coefficient_mono right pv (le_add_of_nonneg_left left.nonneg)
  rw [← central_coefficient_smul]
  apply central_coefficient_mono pv (mid.smul (by norm_num : (0 : ℝ) < 2))
  rw [Matrix.le_iff]
  have id : (2 : ℝ) • W - V = a • P + (1 - a) • Q := by
    unfold V W
    module
  rw [id]
  exact (hp.smul ha.le).add (hq.posSemidef.smul (sub_nonneg.mpr one))

/-- Both estimates use the top coefficient in the same fixed frames.
They therefore have the normalization of the scalar Monge–Ampère equation. -/
theorem central_affine_coefficients {G S : Type*} {C : RegularMassChart G S n}
    {B : G → Matrix (Fin n) (Fin n) ℂ} {g w : G → ℝ} {s T : ℝ}
    (ht : 0 < T) (hs : s ∈ Ioc 0 T) (x : G)
    (sg : ContDiffAt ℝ ∞ (g ∘ C.chart x) 0) (sw : ContDiffAt ℝ ∞ (w ∘ C.chart x) 0)
    (pg : (C.spatialMatrix g x).PosSemidef)
    (pw : ((C.atTime B T).spatialMatrix w x).PosDef) :
    let V := fun t y => (1 - t / T) * g y + t / T * w y
    (s / T) ^ n * ((C.atTime B T).spatialMatrix w x).topCoefficient ≤
        ((C.atTime B s).spatialMatrix (V s) x).topCoefficient ∧
      ((C.atTime B s).spatialMatrix (V s) x).topCoefficient ≤
        (2 : ℝ) ^ n * ((C.atTime B (T / 2)).spatialMatrix (V (T / 2)) x).topCoefficient := by
  intro V
  have mix (t : ℝ) : (C.atTime B t).spatialMatrix (V t) x =
      (1 - t / T) • C.spatialMatrix g x + (t / T) • (C.atTime B T).spatialMatrix w x := by
    have eq : chartLevi (V t ∘ C.chart x) realAxis imagAxis =
        (1 - t / T) • chartLevi (g ∘ C.chart x) realAxis imagAxis +
        (t / T) • chartLevi (w ∘ C.chart x) realAxis imagAxis :=
      chartLevi_mix sg sw (1 - t / T) (t / T) realAxis imagAxis
    simp only [spatialMatrix, atTime, eq]
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ ht.ne']
    module
  rw [mix s, mix (T / 2), show T / 2 / T = 1 / 2 by field_simp]
  exact central_weights pg pw (div_pos hs.1 ht) ((div_le_one ht).mpr hs.2)

end MMPCheck
