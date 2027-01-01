/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolvedDiskLaw
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # An actual smooth disk attaining the old-form loss

The center is normal, with both the reference and the solved coefficient one.
There are no section factors. The background primitive is |z|². -/

open Real InnerProductSpace Laplacian
open scoped Topology

namespace Real

/-- Take real line derivatives in each of the two axes through z. -/
private lemma radial (a b : ℝ) (z : ℂ) :
    Δ (fun w : ℂ => a * ‖w‖ ^ 2 + b * (‖w‖ ^ 2) ^ 2) z =
      4 * (a + 4 * b * ‖z‖ ^ 2) := by
  let f (w : ℂ) := a * ‖w‖ ^ 2 + b * (‖w‖ ^ 2) ^ 2
  have sm : ContDiffAt ℝ 2 (fun w : ℂ => f (z + w)) 0 := by
    have h : ContDiffAt ℝ 2 (fun w : ℂ => ‖z + w‖ ^ 2) 0 :=
      (contDiffAt_const.add contDiffAt_id).norm_sq ℂ
    exact (contDiffAt_const.mul h).add (contDiffAt_const.mul (h.pow 2))
  have trans : Δ (fun w => f (z + w)) 0 = Δ f z := by
    simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left, add_zero]
  have axis (x y : ℝ) :
      deriv (deriv (fun t : ℝ => a * ((x + t)^2 + y^2) +
        b * ((x + t)^2 + y^2)^2)) 0 = 2*a + 4*b*(3*x^2 + y^2) := by
    let g (t : ℝ) := (x+t)^2+y^2
    have dg (t : ℝ) : HasDerivAt g (2*(x+t)) t := by
      simpa [g] using! (((hasDerivAt_id' t).const_add x).pow 2).add_const (y^2)
    have first : deriv (fun t => a * g t + b * (g t)^2) =
        fun t => a * (2*(x+t)) + b * (2*g t*(2*(x+t))) := by
      funext t
      simpa using! (((dg t).const_mul a).add (((dg t).pow 2).const_mul b)).deriv
    have dl := ((hasDerivAt_id' (0 : ℝ)).const_add x).const_mul 2
    have sec := ((dl.const_mul a).add ((((dg 0).const_mul 2).mul dl).const_mul b)).deriv
    change deriv (deriv (fun t => a * g t + b * (g t)^2)) 0 = _
    rw [first]
    refine sec.trans ?_
    unfold g
    ring
  change Δ f z = _
  rw [← trans, ← Real.axisSum_complex sm, Real.axisSum]
  simp only [f, Complex.real_smul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    mul_one, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, ← sq]
  rw [axis z.re z.im]
  simp only [add_comm (z.re ^ 2) ((z.im + _) ^ 2)]
  rw [axis z.im z.re]
  ring

/-- At zero both line restrictions are log (1 + c t²). -/
private lemma log_at_center (c : ℝ) (hc : 0 < c) :
    Δ (fun z : ℂ => log (1 + c * ‖z‖ ^ 2)) 0 = 4 * c := by
  have line : deriv (deriv (fun t : ℝ => log (1 + c * t ^ 2))) 0 = 2 * c := by
    have pos (t : ℝ) : 1 + c * t ^ 2 ≠ 0 := by positivity
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => 1 + c * s ^ 2) (c * (2 * t)) t := by
      simpa using (((hasDerivAt_id' t).pow 2).const_mul c).const_add 1
    have first : deriv (fun t : ℝ => log (1 + c * t ^ 2)) =
        fun t => c * (2 * t) / (1 + c * t ^ 2) := funext fun t =>
      ((hd t).log (pos t)).deriv
    rw [first]
    simpa [mul_comm] using!
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul c).div (hd 0) (pos 0)).deriv
  have smooth : ContDiffAt ℝ 2 (fun z : ℂ => log (1 + c * ‖z‖ ^ 2)) 0 := by
    exact (contDiffAt_const.add
      (contDiffAt_const.mul ((contDiff_norm_sq ℂ).contDiffAt))).log (by simp)
  rw [← Real.axisSum_complex smooth, Real.axisSum]
  simp only [norm_smul, norm_one, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs, line]
  ring

/-- The background has coefficient one. At the origin the
previous full form has coefficient −D and the solved metric has coefficient
one. The loss D/(2h) in the estimate of minus the Levi form is attained. -/
theorem resolved_disk_cost_sharp (h D A₀ : ℝ) (hh : 0 < h) (hd : 0 < D) (ha : 0 ≤ A₀) :
    let L := 1 / (2 * h)
    let b := (A₀ + L * (1 + D)) / 4
    let Q := fun z : ℂ => ‖z‖ ^ 2
    let u := fun z : ℂ => b * (‖z‖ ^ 2) ^ 2
    let v := fun z : ℂ => -(1+D) * ‖z‖ ^ 2
    let G := fun z : ℂ => 1 + 4 * b * ‖z‖ ^ 2
    let R : ℂ → ℝ := (log ∘ G) - L • (u - v)
    let W : ℂ → ℝ := R - L • (Q + v)
    (∀ z, 0 < G z ∧ Δ (Q + u) z / 4 = G z ∧ G z = exp (R z + L * (u z - v z))) ∧
      Δ (Q + v) 0 / 4 = -D ∧ Δ R 0 / 4 = A₀ ∧
      IsResolvedDiskLaw (log ∘ G) ((4 : ℝ)⁻¹ • (Q + u)) u 0 v (L • (u - v))
        L (A₀ + L * D) 1 1 ∧
      -Δ W 0 / 4 = -(A₀ + D / (2*h)) ∧ -Δ W 0 / 4 < -A₀ := by
  intro L b Q u v G R W
  have hl : 0 < L := by unfold L; positivity
  have hb : 0 < b := by unfold b; positivity
  have pg (z : ℂ) : 0 < G z := by unfold G; positivity
  have cq : ContDiffAt ℝ 2 Q 0 := (contDiff_norm_sq ℂ).contDiffAt
  have cu : ContDiffAt ℝ 2 u 0 := contDiffAt_const.mul (cq.pow 2)
  have cv : ContDiffAt ℝ 2 v 0 := contDiffAt_const.mul cq
  have cg : ContDiffAt ℝ 2 (log ∘ G) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul cq)).log (pg 0).ne'
  have cr : ContDiffAt ℝ 2 R 0 := cg.sub ((cu.sub cv).const_smul L)
  have q : Δ Q 0 = 4 := by simpa [Q] using radial 1 0 0
  have new : Δ u 0 = 0 := by simpa [u] using radial 0 b 0
  have prev : Δ v 0 = 4 * -(1+D) := by simpa [v] using radial (-(1+D)) 0 0
  have old : Δ (Q + v) 0 = -(4 * D) := by
    rw [cq.laplacian_add cv, q, prev]
    ring
  have smooth : Δ R 0 = 4 * A₀ := by
    have det : Δ (log ∘ G) 0 = 4 * (4*b) := log_at_center _ (by positivity)
    have hL : ContDiffAt ℝ 2 (L • (u - v)) 0 := (cu.sub cv).const_smul L
    unfold R
    rw [cg.laplacian_sub hL,
      laplacian_smul L (show ContDiffAt ℝ 2 (u - v) 0 from cu.sub cv), smul_eq_mul,
      cu.laplacian_sub cv, det, new, prev]
    unfold b
    ring
  have remainder : -Δ W 0 / 4 = -(A₀ + L * D) := by
    have hL : ContDiffAt ℝ 2 (L • (Q + v)) 0 := (cq.add cv).const_smul L
    unfold W
    rw [cr.laplacian_sub hL,
      laplacian_smul L (show ContDiffAt ℝ 2 (Q + v) 0 from cq.add cv),
      smul_eq_mul, old, smooth]
    ring
  refine ⟨fun z => ⟨pg z, ?_, ?_⟩, by linarith, by linarith, ?_, ?_, ?_⟩
  · have eq : Δ (Q + u) z = 4 * G z := by
      simpa [G, Q, u, Pi.add_def] using radial 1 b z
    rw [eq]
    ring
  · simp only [R, Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      sub_add_cancel, exp_log (pg z)]
  · refine ⟨Q, R, A₀, D, cq, cv, cr, cu, contDiffAt_const, ?_, by linarith,
      by linarith, rfl, ?_⟩
    · exact Filter.Eventually.of_forall fun z => by
        simp [R, smul_eq_mul, sub_add_cancel]
    · rw [add_zero, q]
      norm_num
  · rw [remainder]
    unfold L
    ring
  · rw [remainder]
    linarith [mul_pos hl hd]

end Real
