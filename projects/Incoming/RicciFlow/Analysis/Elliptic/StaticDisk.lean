/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AffineDiskForm

/-! # A static positive form in the lower time barrier -/

open Set Matrix
open scoped MatrixOrder ComplexOrder

namespace Complex

variable {X : Type*} {F D : ℝ × X → ℝ} {w ℓ : X → ℝ}
  {a t b m d s : ℝ} {n : ℕ}

/-- Slice at a positive starting time, later reference, pole in the
starting class and solution at the observation time. The constant m
bounds the reference log volume relative to the same density. -/
def HasStaticTimeForms (n : ℕ) (a t b m : ℝ) (F D : ℝ × X → ℝ) (w ℓ : X → ℝ) : Prop :=
  ∀ x, ∃ (γ : (Fin n → ℂ) → ℂ → X)
    (A B H G W P : Matrix (Fin n) (Fin n) ℂ) (ρ : ℝ),
    (∀ v, γ v 0 = x) ∧ H.PosSemidef ∧ P.PosSemidef ∧ G.PosDef ∧ W.PosDef ∧
    IsDiskForm γ (fun y => F (a, y)) (H - (A + a • B)) ∧
    IsDiskForm γ ℓ (P - (A + a • B)) ∧ IsDiskForm γ w (W - (A + b • B)) ∧
    IsDiskForm γ (fun y => F (t, y)) (G - (A + t • B)) ∧
    m ≤ 2 * Real.log W.det.re - ρ ∧ D (t, x) = 2 * Real.log G.det.re - ρ

/-- Leave a small positive weight d for a pole potential. -/
noncomputable def staticGap (a t s d : ℝ) (F : ℝ × X → ℝ) (w ℓ : X → ℝ) (x : X) : ℝ :=
  (1 - s - d) * F (a, x) + s * w x + d * ℓ x - F (t, x)

/-- At a spatial maximum the form at time t dominates s times the
reference. The pole is inserted in the starting class. -/
theorem HasStaticTimeForms.rate (data : HasStaticTimeForms n a t b m F D w ℓ)
    (hs : 0 < s) (hd : 0 ≤ d) (room : 0 ≤ 1 - s - d) (time : t = a + s * (b - a))
    {x : X} (high : IsMaxOn (staticGap a t s d F w ℓ) univ x) :
    m + 2 * n * Real.log s ≤ D (t, x) := by
  obtain ⟨γ, A, B, H, G, W, P, ρ, center, hh, hp, hg, hw, start, pole, ref, sol, lo, eq⟩ :=
    data x
  have h := ((start.mix ref (1 - s - d) s).mix pole 1 d).mix sol 1 (-1)
  have cancel : (1 : ℝ) • ((1 : ℝ) • ((1 - s - d) • (H - (A + a • B)) +
      s • (W - (A + b • B))) + d • (P - (A + a • B))) +
      (-1 : ℝ) • (G - (A + t • B)) =
      (1 - s - d) • H + s • W + d • P - G := by
    rw [time]
    module
  rw [cancel] at h
  have disks : HasLeviDisks (staticGap a t s d F w ℓ) x
      ((1 - s - d) • H + s • W + d • P - G) := by
    intro v
    obtain ⟨f, cf, ev, form⟩ := h v
    refine ⟨γ v, f, center v, cf.continuous, ?_, form⟩
    unfold staticGap
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using ev
  have order := disks.nonpos
    (((hh.smul room).1.add (hw.smul hs).1).add (hp.smul hd).1 |>.sub hg.1) high
  have cmp : s • W ≤ G := by
    apply le_trans _ (sub_nonpos.mp order)
    exact (le_add_of_nonneg_left (smul_nonneg room hh.nonneg)).trans
      (le_add_of_nonneg_right (smul_nonneg hd hp.nonneg))
  have det := (hw.smul hs).log_volume_mono hg cmp
  rw [hw.log_volume_smul hs, Fintype.card_fin] at det
  linarith

end Complex
