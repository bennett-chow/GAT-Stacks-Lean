/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialHalfDisk

/-! # A gradient estimate by reflection -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open ContinuousLinearMap Complex
open private reflection refl_trace trace_linear bowl bowl_value bowl_smooth bowl_trace
  bowl_gradient from SpatialBowl

open private halfDisk half_max edge_bound from SpatialHalfDisk

/-- The reflection fixes the imaginary axis. Its trace is unchanged,
so the difference can be controlled by a single quadratic on the
right half-disk. The one-sided derivative yields the desired estimate. -/
theorem spatial_reflection (r M : ℝ) : SpatialReflection r M := by
  intro hr hm
  let A := 2 * M / r ^ 2
  let B := A + M + 1
  let L := (A + B) * r
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L / 2, by positivity, ?_⟩
  intro u hu
  let v := u ∘ reflection
  let w := (1 : ℝ) • u + (-1 : ℝ) • v
  let f := (1 : ℝ) • w + (-1 : ℝ) • bowl A B L
  have val (z : ℂ) : f z = u z - u (reflection z) - bowl A B L z := by
    simp [f, w, v, sub_eq_add_neg]
  have mem (z) (hz : z ∈ closedBall (0 : ℂ) r) : reflection z ∈ closedBall (0 : ℂ) r := by
    simpa [reflection, mem_closedBall] using hz
  have dv (z) (hz : z ∈ closedBall (0 : ℂ) r) : ContDiffAt ℝ 2 v z :=
    (hu _ (mem z hz)).1.comp z reflection.contDiff.contDiffAt
  have dw (z) (hz : z ∈ closedBall (0 : ℂ) r) : ContDiffAt ℝ 2 w z :=
    ((hu z hz).1.const_smul (1 : ℝ)).add ((dv z hz).const_smul (-1 : ℝ))
  have dh (z) (hz : z ∈ closedBall (0 : ℂ) r) : ContDiffAt ℝ 2 f z :=
    ((dw z hz).const_smul (1 : ℝ)).add ((bowl_smooth A B L z).const_smul (-1 : ℝ))
  have lap (z) (hz : z ∈ closedBall (0 : ℂ) r) : 0 < spatialPlaneTrace f z 1 := by
    unfold f
    rw [trace_linear 1 (-1) (dw z hz) (bowl_smooth A B L z), bowl_trace]
    unfold w
    rw [trace_linear 1 (-1) (hu z hz).1 (dv z hz)]
    unfold v
    rw [refl_trace u z (hu _ (mem z hz)).1]
    unfold B
    linarith only [(abs_le.mp (hu z hz).2.2).1, (abs_le.mp (hu _ (mem z hz)).2.2).2]
  have bd (z) (hz : z ∈ halfDisk r) (side : z.re = 0 ∨ ‖z‖ = r) : f z ≤ 0 := by
    rw [val]
    rcases side with h | h
    · have eq : reflection z = z := by apply Complex.ext <;> simp [reflection, h]
      rw [eq, bowl_value, h]
      linarith only [mul_nonneg ha (sq_nonneg z.im)]
    have high : 2 * M ≤ bowl A B L z := by
      refine le_trans ?_ (edge_bound A B r ha hb z hz.2 h)
      exact (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).ge
    linarith only [high, (abs_le.mp (hu z hz.1).2.1).2, (abs_le.mp (hu _ (mem z hz.1)).2.1).1]
  have slope := half_max r hr f dh lap (by simp [val, bowl_value]) bd
  have zero : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have du := (hu 0 zero).1.differentiableAt (by decide)
  have ds := (dw 0 zero).differentiableAt (by decide)
  have dq := (bowl_smooth A B L 0).differentiableAt (by decide)
  have dt := (dv 0 zero).differentiableAt (by decide)
  unfold f at slope
  rw [fderiv_add (ds.const_smul (1 : ℝ)) (dq.const_smul (-1 : ℝ)),
    fderiv_const_smul ds, fderiv_const_smul dq] at slope
  unfold w at slope
  rw [fderiv_add (du.const_smul (1 : ℝ)) (dt.const_smul (-1 : ℝ)),
    fderiv_const_smul du, fderiv_const_smul dt] at slope
  unfold v at slope
  rw [fderiv_comp _ (show DifferentiableAt ℝ u (reflection 0) by simpa using du)
    reflection.differentiableAt, reflection.hasFDerivAt.fderiv] at slope
  have one : reflection 1 = -1 := by simp [reflection]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, one, map_zero, map_neg,
    bowl_gradient] at slope
  linarith only [slope]


end MMPCheck.Projective
end
