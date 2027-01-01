/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.TrajectoryDistortion
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finite accumulation of actual trajectory distortion

The actual initial transition is the identity on the seed, so only stages
from one to N-1 contribute to the exponential error sum. The one-step
estimates are derived from the original family and the actual maps.
No integral domination or final Dini conclusion is assumed or asserted.
-/
open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- The finite actual distance is bounded by the seed distance times explicit
exponentials of the sampled terminal coherence errors. Stage zero costs zero. -/
theorem dist_finiteMap_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (N : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1) (ρ : ℕ → ℝ)
    (hnear : ∀ j ∈ Finset.Ico 1 N,
      dist (d.limitMap hF a) (d.limitMap hF a') ≤
        (2 * (1 / 1000 : ℝ) ^ j) / 80)
    (hshell : ∀ j ∈ Finset.Ico 1 N,
      2 * (2 * (1 / 1000 : ℝ) ^ j) ≤ ρ j ∧
      ρ j ≤ 3 * (2 * (1 / 1000 : ℝ) ^ j)) :
    let Q := ∑ j ∈ Finset.Ico 1 N,
      (coherenceError (ball 0 1) c L (d.limitMap hF a) (ρ j) ((10 : ℝ) ^ 8)).toReal ^ 2
    Real.exp (-128 * (squashDistortionBound M₁ M₂ : ℝ) * Q) * dist (a : E) (a' : E) ≤
        dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
      dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
        Real.exp (64 * (squashDistortionBound M₁ M₂ : ℝ) * Q) * dist (a : E) (a' : E) := by
  let K : ℝ := squashDistortionBound M₁ M₂
  let e (j : ℕ) :=
    (coherenceError (ball 0 1) c L (d.limitMap hF a) (ρ j) ((10 : ℝ) ^ 8)).toReal
  change Real.exp (-128 * K * (∑ j ∈ Finset.Ico 1 N, e j ^ 2)) *
      dist (a : E) (a' : E) ≤ dist (d.finiteMap hF N a) (d.finiteMap hF N a') ∧
    dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
      Real.exp (64 * K * (∑ j ∈ Finset.Ico 1 N, e j ^ 2)) * dist (a : E) (a' : E)
  revert hnear hshell
  induction N with
  | zero =>
    intro _hnear _hshell
    simp [finiteMap]
  | succ N ih =>
    intro hnear hshell
    by_cases hN : N = 0
    · subst N
      simp [d.finiteMap_one_eq_self hF]
    have h1N : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have hsubset {j : ℕ} (hj : j ∈ Finset.Ico 1 N) :
        j ∈ Finset.Ico 1 (N + 1) := by
      rw [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, by omega⟩
    have hprev := ih (fun j hj => hnear j (hsubset hj))
      (fun j hj => hshell j (hsubset hj))
    have hNmem : N ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨h1N, by omega⟩
    have hstep := d.dist_finiteMap_succ_exp_bounds hF hsmall hquad N a a' hx
      (hnear N hNmem) (hshell N hNmem).1 (hshell N hNmem).2
    change Real.exp (-128 * K * e N ^ 2) *
        dist (d.finiteMap hF N a) (d.finiteMap hF N a') ≤
      dist (d.finiteMap hF (N + 1) a) (d.finiteMap hF (N + 1) a') ∧
      dist (d.finiteMap hF (N + 1) a) (d.finiteMap hF (N + 1) a') ≤
        Real.exp (64 * K * e N ^ 2) *
          dist (d.finiteMap hF N a) (d.finiteMap hF N a') at hstep
    rw [Finset.sum_Ico_succ_top h1N]
    constructor
    · calc
        _ = Real.exp (-128 * K * e N ^ 2) *
            (Real.exp (-128 * K * (∑ j ∈ Finset.Ico 1 N, e j ^ 2)) *
              dist (a : E) (a' : E)) := by rw [mul_add, Real.exp_add]; ring
        _ ≤ Real.exp (-128 * K * e N ^ 2) *
            dist (d.finiteMap hF N a) (d.finiteMap hF N a') :=
          mul_le_mul_of_nonneg_left hprev.1 (Real.exp_pos _).le
        _ ≤ dist (d.finiteMap hF (N + 1) a) (d.finiteMap hF (N + 1) a') := hstep.1
    · calc
        _ ≤ Real.exp (64 * K * e N ^ 2) *
            dist (d.finiteMap hF N a) (d.finiteMap hF N a') := hstep.2
        _ ≤ Real.exp (64 * K * e N ^ 2) *
            (Real.exp (64 * K * (∑ j ∈ Finset.Ico 1 N, e j ^ 2)) *
              dist (a : E) (a' : E)) :=
          mul_le_mul_of_nonneg_left hprev.2 (Real.exp_pos _).le
        _ = _ := by rw [mul_add, Real.exp_add]; ring

end Reifenberg.CutoffData
end

open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- Accumulate actual one-step distortion over a finite interval of stages.
The starting distance is on the actual finite image, not on a rebuilt family. -/
theorem dist_finiteMap_segment_exp_bounds
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * δ ^ 2 ≤ 1)
    (m N : ℕ) (a a' : L 0 ((c 0 + 2) / 2))
    (hx : d.limitMap hF a ∈ ball (0 : E) 1) (ρ : ℕ → ℝ)
    (hnear : ∀ j ∈ Finset.Ico m (m + N),
      dist (d.limitMap hF a) (d.limitMap hF a') ≤
        (2 * (1 / 1000 : ℝ) ^ j) / 80)
    (hshell : ∀ j ∈ Finset.Ico m (m + N),
      2 * (2 * (1 / 1000 : ℝ) ^ j) ≤ ρ j ∧
      ρ j ≤ 3 * (2 * (1 / 1000 : ℝ) ^ j)) :
    let Q := ∑ j ∈ Finset.Ico m (m + N),
      (coherenceError (ball 0 1) c L (d.limitMap hF a) (ρ j) ((10 : ℝ) ^ 8)).toReal ^ 2
    Real.exp (-128 * (squashDistortionBound M₁ M₂ : ℝ) * Q) *
        dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤
      dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') ∧
      dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') ≤
        Real.exp (64 * (squashDistortionBound M₁ M₂ : ℝ) * Q) *
          dist (d.finiteMap hF m a) (d.finiteMap hF m a') := by
  let K : ℝ := squashDistortionBound M₁ M₂
  let e (j : ℕ) :=
    (coherenceError (ball 0 1) c L (d.limitMap hF a) (ρ j) ((10 : ℝ) ^ 8)).toReal
  change Real.exp (-128 * K * (∑ j ∈ Finset.Ico m (m + N), e j ^ 2)) *
      dist (d.finiteMap hF m a) (d.finiteMap hF m a') ≤
        dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') ∧
    dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') ≤
      Real.exp (64 * K * (∑ j ∈ Finset.Ico m (m + N), e j ^ 2)) *
        dist (d.finiteMap hF m a) (d.finiteMap hF m a')
  revert hnear hshell
  induction N with
  | zero =>
    intro _hnear _hshell
    simp
  | succ N ih =>
    intro hnear hshell
    have hsubset {j : ℕ} (hj : j ∈ Finset.Ico m (m + N)) :
        j ∈ Finset.Ico m (m + (N + 1)) := by
      rw [Finset.mem_Ico] at hj ⊢
      omega
    have hprev := ih (fun j hj => hnear j (hsubset hj))
      (fun j hj => hshell j (hsubset hj))
    have htop : m + N ∈ Finset.Ico m (m + (N + 1)) := by
      rw [Finset.mem_Ico]
      omega
    have hstep := d.dist_finiteMap_succ_exp_bounds hF hsmall hquad (m + N)
      a a' hx (hnear (m + N) htop) (hshell (m + N) htop).1
        (hshell (m + N) htop).2
    change Real.exp (-128 * K * e (m + N) ^ 2) *
        dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') ≤
      dist (d.finiteMap hF (m + N + 1) a) (d.finiteMap hF (m + N + 1) a') ∧
      dist (d.finiteMap hF (m + N + 1) a) (d.finiteMap hF (m + N + 1) a') ≤
        Real.exp (64 * K * e (m + N) ^ 2) *
          dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') at hstep
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m N)]
    constructor
    · calc
        _ = Real.exp (-128 * K * e (m + N) ^ 2) *
            (Real.exp (-128 * K * (∑ j ∈ Finset.Ico m (m + N), e j ^ 2)) *
              dist (d.finiteMap hF m a) (d.finiteMap hF m a')) := by
          rw [mul_add, Real.exp_add]
          ring
        _ ≤ Real.exp (-128 * K * e (m + N) ^ 2) *
            dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') :=
          mul_le_mul_of_nonneg_left hprev.1 (Real.exp_pos _).le
        _ ≤ _ := hstep.1
    · calc
        _ ≤ Real.exp (64 * K * e (m + N) ^ 2) *
            dist (d.finiteMap hF (m + N) a) (d.finiteMap hF (m + N) a') := hstep.2
        _ ≤ Real.exp (64 * K * e (m + N) ^ 2) *
            (Real.exp (64 * K * (∑ j ∈ Finset.Ico m (m + N), e j ^ 2)) *
              dist (d.finiteMap hF m a) (d.finiteMap hF m a')) :=
          mul_le_mul_of_nonneg_left hprev.2 (Real.exp_pos _).le
        _ = _ := by rw [mul_add, Real.exp_add]; ring

end Reifenberg.CutoffData
end
