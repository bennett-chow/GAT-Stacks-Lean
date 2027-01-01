/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLogDefect

/-! # Quadratic error for the logarithmic volume of the real Gram matrix -/

noncomputable section
open scoped Matrix.Norms.Elementwise Topology ContDiff
open Filter Set Matrix DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

/-- The normalized determinant increment is s times a smooth
quantity. Compose the scalar defect with that increment before
factoring out the square. -/
theorem spatial_log_determinant : SpatialLogDeterminant := by
  intro m Mat
  let D := (Mat × Mat) × ℝ
  obtain ⟨R,hR,h⟩ := native_determinant_quadratic m
  obtain ⟨F,hF⟩ := spatial_log_defect
  let p (z : D) := ((z.1.1 + z.1.2).det - z.1.1.det - R (z.1, 1)) / z.1.1.det
  let q (z : D) := R z / z.1.1.det
  let k (z : D) := p z + z.2 * q z
  refine ⟨fun z => (q z + k z ^ 2 * F (z.2 * k z)) / 2, ?_⟩
  intro A B s ha hb
  let z : D := ((A,B),s)
  have hp : p z = (A.adjugate * B).trace / A.det := by
    have ht := h A B 1
    rw [one_smul,one_mul,one_pow,one_mul] at ht
    unfold p z
    dsimp only
    rw [ht]
    ring
  have htrace : p z = (A⁻¹ * B).trace := by
    rw [hp, DifferentialGeometry.Integral.Measure.adjugate_eq_det_smul_inv
      (isUnit_iff_ne_zero.mpr ha.ne'), Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ ha.ne']
  have eq : (A + s • B).det / A.det = 1 + s * k z := by
    rw [h A B s, show k z = p z + s * q z from rfl, hp]
    change _ = 1 + s * (_ + s * (R ((A,B),s) / A.det))
    field_simp
    ring
  obtain ⟨hf,ef⟩ := hF (s * k z) (eq ▸ div_pos hb ha)
  constructor
  · have h₁ : ContDiff ℝ ∞ (fun z : D => z.1.1) := by fun_prop
    have h₂ : ContDiff ℝ ∞ (fun z : D => z.1.2) := by fun_prop
    have ht : ContDiff ℝ ∞ (fun z : D => z.2) := contDiff_snd
    have hm := Matrix.contDiff_det.comp h₁
    have hr : ContDiff ℝ ∞ (fun z : D => R (z.1, 1)) :=
      hR.comp (contDiff_fst.prodMk contDiff_const)
    have hP : ContDiffAt ℝ ∞ p z :=
      (((Matrix.contDiff_det.comp (h₁.add h₂)).sub hm).sub hr).contDiffAt.div
        hm.contDiffAt ha.ne'
    have hQ : ContDiffAt ℝ ∞ q z := hR.contDiffAt.div hm.contDiffAt ha.ne'
    have hk : ContDiffAt ℝ ∞ k z := hP.add (ht.contDiffAt.mul hQ)
    exact (hQ.add ((hk.pow 2).mul (hf.comp z (ht.contDiffAt.mul hk)))).div_const _
  · rw [eq, ef, ← htrace]
    change _ = s ^ 2 * ((q z + k z ^ 2 * F (s * k z)) / 2)
    rw [show k z = p z + s * q z from rfl]
    ring


end MMPCheck.Projective
end
