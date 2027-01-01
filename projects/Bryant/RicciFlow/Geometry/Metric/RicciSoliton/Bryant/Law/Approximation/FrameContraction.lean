/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CylindricalCurvature

/-! # The cylindrical curvature action on symmetric two-tensors

This is the spectral calculation behind the four-dimensional Brendle pinching
estimate. The trace and the entries with a normal index account for the
difference between the full squared norm and its transverse trace-free part.
-/

noncomputable section
open scoped BigOperators
namespace BryantBlueprint

/-- Components of a covariant two-tensor in a four-dimensional frame. -/
abbrev FrameMatrix := Fin 4 → Fin 4 → ℝ

/-- Hilbert–Schmidt pairing of two matrices in an orthonormal frame. -/
def frameInner (A B : FrameMatrix) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Curvature acting on a two-tensor in the chosen orthonormal frame. -/
def frameCurvatureAction (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (T : FrameMatrix)
    (a b : Fin 4) : ℝ := ∑ i, ∑ j, R a i j b * T i j

private theorem sum_four_abs_le {A : Fin 4 → ℝ} {b : ℝ} (h : ∀ i, |A i| ≤ b) :
    |∑ i, A i| ≤ 4*b := by
  calc
    _ ≤ ∑ i, |A i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Fin 4, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- An entrywise perturbation of the curvature tensor contributes at most the
component error times the squared norm, up to the explicit dimension constant. -/
theorem frameCurvatureAction_error {R S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {T : FrameMatrix} {r d h : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hcurv : ∀ i j k l, |r * R i j k l - S i j k l| ≤ d) (hT : ∀ i j, |T i j| ≤ h) :
    |r*frameInner (frameCurvatureAction R T) T - frameInner (frameCurvatureAction S T) T| ≤
      256*d*h^2 := by
  let D := fun a b i j => (r*R a i j b - S a i j b) * T i j * T a b
  have hb (a b i j) : |D a b i j| ≤ d*h^2 := by
    dsimp only [D]
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hcurv ..) (hT ..) (abs_nonneg _) hd) (hT ..) (abs_nonneg _)
      (mul_nonneg hd hh)
  have hsum := sum_four_abs_le fun a => sum_four_abs_le fun b =>
    sum_four_abs_le fun i => sum_four_abs_le fun j => hb a b i j
  have heq : r*frameInner (frameCurvatureAction R T) T - frameInner (frameCurvatureAction S T) T =
      ∑ a, ∑ b, ∑ i, ∑ j, D a b i j := by
    unfold frameInner frameCurvatureAction D
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [heq]
  apply hsum.trans_eq
  ring

private theorem hdelta_succ (i j : Fin 3) :
    horizontalDelta i.succ j.succ = if i = j then 1 else 0 := by
  simp [horizontalDelta]

private theorem hdelta_z (i : Fin 4) : horizontalDelta 0 i = 0 ∧ horizontalDelta i 0 = 0 := by
  by_cases hi : i = 0 <;> simp [horizontalDelta, hi]

/-- The cylinder action in a pair of tangential slots is the trace minus the transpose. -/
theorem frameCurvatureAction_cylinder_succ (T : FrameMatrix) (a b : Fin 3) :
    frameCurvatureAction cylinderCurvatureEntry T a.succ b.succ =
      1/4 * ((if a = b then ∑ i : Fin 3, T i.succ i.succ else 0) - T b.succ a.succ) := by
  unfold frameCurvatureAction
  rw [Fin.sum_univ_succ]
  simp only [cylinderCurvatureEntry, (hdelta_z _).1, zero_mul, mul_zero, sub_self]
  simp_rw [Fin.sum_univ_succ (f := fun j : Fin 4 => _)]
  simp only [(hdelta_z _).2, zero_mul, mul_zero, sub_self, zero_add, hdelta_succ]
  by_cases hab : a = b
  · subst b
    simp only [ite_true, one_mul, sub_mul, Finset.mul_sum, mul_sub]
    simp [Finset.sum_sub_distrib, mul_ite, ite_mul]
  · simp [hab, mul_ite, ite_mul]

/-- Components with a normal free index vanish. -/
theorem frameCurvatureAction_cylinder_normal (T : FrameMatrix) (a : Fin 4) :
    frameCurvatureAction cylinderCurvatureEntry T 0 a = 0 ∧
      frameCurvatureAction cylinderCurvatureEntry T a 0 = 0 := by
  simp [frameCurvatureAction, cylinderCurvatureEntry, (hdelta_z _).1, (hdelta_z _).2]

/-- Exact quadratic form of the cylindrical curvature action. -/
theorem frameInner_cylinder (T : FrameMatrix) (hT : ∀ i j, T i j = T j i) :
    4*frameInner (frameCurvatureAction cylinderCurvatureEntry T) T =
      (∑ i : Fin 3, T i.succ i.succ)^2 -
        ∑ i : Fin 3, ∑ j : Fin 3, (T i.succ j.succ)^2 := by
  unfold frameInner
  rw [Fin.sum_univ_succ]
  simp only [(frameCurvatureAction_cylinder_normal T _).1, zero_mul,
    Finset.sum_const_zero, zero_add]
  simp_rw [Fin.sum_univ_succ (f := fun j : Fin 4 => _)]
  simp only [(frameCurvatureAction_cylinder_normal T _).2, zero_mul, zero_add,
    frameCurvatureAction_cylinder_succ]
  have hfac (a b : ℝ) : 4*(1/4*a*b) = a*b := by ring
  simp only [Finset.mul_sum, hfac]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hT j.succ i.succ, sq]

end BryantBlueprint
