/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Setup
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryCorrection
import RicciFlow.CheegerJiangNaber.Entropy.Pinching

/-! Increasing the boundary-error constant increases signed entropy drops.
Absolute pinching costs inherit this only after the original drop is nonnegative.
These lemmas compare the same kernel and cutoff; they do not identify independently
chosen entropy setups or supply the geometric monotonicity theorem. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Exact change in a signed entropy drop when only the correction constant changes. -/
theorem LocalEntropySetup.entropy_drop_change_error
    {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (C D : ℝ) (x : M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    A.entropy n D a x - A.entropy n D b x =
      A.entropy n C a x - A.entropy n C b x +
        (D - C) * δ ^ 2 * ∫ t in a..b, Real.exp (-1 / (100 * δ ^ 2 * t)) := by
  have hj := intervalIntegral.integral_interval_sub_left
    (entropyBoundaryError_intervalIntegrable δ (ha.trans hab))
    (entropyBoundaryError_intervalIntegrable δ ha)
  simp only [LocalEntropySetup.entropy, localPointedEntropy]
  rw [← hj]
  ring

/-- Signed drops are monotone in the correction constant, without assuming
entropy monotonicity in time. -/
theorem LocalEntropySetup.entropy_drop_mono_error
    {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (x : M)
    {C D a b : ℝ} (hCD : C ≤ D) (ha : 0 ≤ a) (hab : a ≤ b) :
    A.entropy n C a x - A.entropy n C b x ≤
      A.entropy n D a x - A.entropy n D b x := by
  rw [A.entropy_drop_change_error n C D x ha hab]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hCD) (sq_nonneg δ))
    (intervalIntegral.integral_nonneg_of_forall hab (fun t => (Real.exp_pos _).le)))

/-- Absolute drops are monotone after the smaller-constant entropy is known to
be nonincreasing over the time interval. This premise cannot be dropped. -/
theorem LocalEntropySetup.abs_entropy_drop_mono_error
    {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n : ℕ) (x : M)
    {C D a b : ℝ} (hCD : C ≤ D) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdrop : A.entropy n C b x ≤ A.entropy n C a x) :
    |A.entropy n C b x - A.entropy n C a x| ≤
      |A.entropy n D b x - A.entropy n D a x| := by
  have hh := A.entropy_drop_mono_error n x hCD ha hab
  rw [abs_sub_comm (A.entropy n C b x), abs_sub_comm (A.entropy n D b x),
    abs_of_nonneg (sub_nonneg.mpr hdrop),
    abs_of_nonneg ((sub_nonneg.mpr hdrop).trans hh)]
  exact hh

/-- The same comparison holds for a finite configuration of centers. -/
theorem LocalEntropySetup.entropyTupleCost_mono_error
    {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}
    (A : LocalEntropySetup g p δ Ccut) (n k : ℕ) (z : Fin (k + 1) → M)
    {C D a b : ℝ} (hCD : C ≤ D) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdrop : ∀ i, A.entropy n C b (z i) ≤ A.entropy n C a (z i)) :
    entropyTupleCost (A.entropy n C) k a b z ≤
      entropyTupleCost (A.entropy n D) k a b z := by
  apply Finset.sum_le_sum
  intro i _
  exact ENNReal.ofReal_le_ofReal (A.abs_entropy_drop_mono_error n (z i) hCD ha hab (hdrop i))

end CheegerJiangNaber
