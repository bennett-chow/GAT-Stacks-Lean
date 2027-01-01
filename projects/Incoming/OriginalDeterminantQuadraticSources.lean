/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDeterminantQuadratic
import OriginalPoissonBalanceSources

/-! # The quadratic remainder of the physical volume ratio -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The first coefficient is the square root ratio times half
the real trace. No inversion of the step is needed at zero. -/
def nativeRatioQuadraticContract : Prop :=
  ∀ m : ℕ,
    let Mat := Matrix (Fin m) (Fin m) ℝ
    ∃ R : Mat × (Mat × Mat) × ℝ → ℝ,
      ∀ (H A B : Mat) (s : ℝ), 0 < H.det → 0 < A.det → 0 < (A + s • B).det →
        ContDiffAt ℝ ∞ R (H, (A, B), s) ∧
        Real.sqrt ((A + s • B).det / H.det) - Real.sqrt (A.det / H.det) -
          s * (Real.sqrt (A.det / H.det) * ((A⁻¹ * B).trace / 2)) =
            s ^ 2 * R (H, (A, B), s)

private theorem root_remainder (x y p q T s : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hp : p = x ^ 2 * T) (h : y ^ 2 = x ^ 2 + s * p + s ^ 2 * q) :
    y - x - s * (x * (T / 2)) =
      s ^ 2 * ((q - ((p + s * q) / (y + x)) ^ 2) / (2 * x)) := by
  let k := (p + s * q) / (y + x)
  have hk : y - x = s * k := by
    unfold k
    rw [← mul_div_assoc, eq_div_iff (add_pos hy hx).ne']
    linarith only [h]
  apply mul_left_cancel₀ (show 2 * x ≠ 0 by positivity)
  rw [mul_left_comm (2 * x) (s ^ 2), mul_div_cancel₀ _ (by positivity : 2 * x ≠ 0)]
  change 2 * x * (y - x - s * (x * (T / 2))) = s ^ 2 * (q - k ^ 2)
  linarith only [h, congrArg (fun z : ℝ => z ^ 2) hk, congrArg (s * ·) hp]

/-- Factor the second-order density error without dividing by s. -/
theorem native_ratio_quadratic : nativeRatioQuadraticContract := by
  intro m
  let Mat := Matrix (Fin m) (Fin m) ℝ
  let D := Mat × (Mat × Mat) × ℝ
  obtain ⟨R, hR, h⟩ := native_determinant_quadratic m
  let x (z : D) := Real.sqrt (z.2.1.1.det / z.1.det)
  let y (z : D) := Real.sqrt ((z.2.1.1 + z.2.2 • z.2.1.2).det / z.1.det)
  let p (z : D) :=
    ((z.2.1.1 + z.2.1.2).det - z.2.1.1.det - R (z.2.1, 1)) / z.1.det
  let q (z : D) := R z.2 / z.1.det
  refine ⟨fun z => (q z - ((p z + z.2.2 * q z) / (y z + x z)) ^ 2) / (2 * x z), ?_⟩
  intro H A B s hh ha hb
  let z : D := (H, (A, B), s)
  have hx : 0 < x z := Real.sqrt_pos.mpr (div_pos ha hh)
  have hy : 0 < y z := Real.sqrt_pos.mpr (div_pos hb hh)
  constructor
  · have h₀ : ContDiff ℝ ∞ (fun z : D => z.1.det) :=
      Matrix.contDiff_det.comp contDiff_fst
    have h₁ : ContDiff ℝ ∞ (fun z : D => z.2.1.1) := by fun_prop
    have h₂ : ContDiff ℝ ∞ (fun z : D => z.2.1.2) := by fun_prop
    have ht : ContDiff ℝ ∞ (fun z : D => z.2.2) := by fun_prop
    have hm := Matrix.contDiff_det.comp h₁
    have hn := Matrix.contDiff_det.comp (h₁.add (ht.smul h₂))
    have hX : ContDiffAt ℝ ∞ x z :=
      (hm.contDiffAt.div h₀.contDiffAt hh.ne').sqrt (div_pos ha hh).ne'
    have hY : ContDiffAt ℝ ∞ y z :=
      (hn.contDiffAt.div h₀.contDiffAt hh.ne').sqrt (div_pos hb hh).ne'
    have hr : ContDiff ℝ ∞ (fun z : D => R (z.2.1, 1)) :=
      hR.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
    have hP : ContDiffAt ℝ ∞ p z :=
      (((Matrix.contDiff_det.comp (h₁.add h₂)).sub hm).sub hr).contDiffAt.div
        h₀.contDiffAt hh.ne'
    have hQ : ContDiffAt ℝ ∞ q z :=
      (hR.comp contDiff_snd).contDiffAt.div h₀.contDiffAt hh.ne'
    have hk := (hP.add (ht.contDiffAt.mul hQ)).div (hY.add hX) (add_pos hy hx).ne'
    exact (hQ.sub (hk.pow 2)).div (contDiffAt_const.mul hX)
      (mul_pos (by norm_num : (0 : ℝ) < 2) hx).ne'
  · have hxx : x z ^ 2 = A.det / H.det := Real.sq_sqrt (div_pos ha hh).le
    have hyy : y z ^ 2 = (A + s • B).det / H.det := Real.sq_sqrt (div_pos hb hh).le
    have hp : p z = (A.adjugate * B).trace / H.det := by
      have h₁ := h A B 1
      rw [one_smul, one_mul, one_pow, one_mul] at h₁
      unfold p z
      dsimp only
      rw [h₁]
      ring
    apply root_remainder (x z) (y z) (p z) (q z) (A⁻¹ * B).trace s hx hy
    · rw [hp, hxx, DifferentialGeometry.Integral.Measure.adjugate_eq_det_smul_inv
        (isUnit_iff_ne_zero.mpr ha.ne'), Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    · rw [hyy, hxx, hp, h A B s]
      change _ = _ + _ + s ^ 2 * (R ((A, B), s) / H.det)
      ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ratio_quadratic))

end DifferentialGeometry.PDE.RicciFlow
end
