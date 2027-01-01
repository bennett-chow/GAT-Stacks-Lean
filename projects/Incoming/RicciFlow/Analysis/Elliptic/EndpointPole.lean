/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AffineTimeChart

/-! # A single pole for every restart above a positive cutoff -/

open Set Real Matrix
open scoped ContDiff MatrixOrder ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} {n : ℕ} {C : RegularMassChart X Y n}
  {B : X → Matrix (Fin n) (Fin n) ℂ} {a b l : ℝ} {ψ : X → ℝ}

/-- Endpoint positivity yields the whole interval. A pole in the class
at b is multiplied by l/b for all restart times a between l and b. -/
theorem spatialMatrix_scaled_pole (initial : ∀ x, (C.background x).PosSemidef)
    (last : ∀ x, ((C.atTime B b).background x).PosSemidef)
    (pl : ∀ x, ContDiffAt ℝ ∞ (ψ ∘ C.chart x) 0)
    (pos : ∀ x, ((C.atTime B b).spatialMatrix ψ x).PosSemidef)
    (hb : 0 < b) (hl : 0 ≤ l) (ha : a ∈ Icc l b) (x : X) :
    ((C.atTime B a).spatialMatrix (fun y => l / b * ψ y) x).PosSemidef := by
  have scale :
      chartLevi ((fun y => l / b * ψ y) ∘ C.chart x) realAxis imagAxis =
        (l / b) • chartLevi (ψ ∘ C.chart x) realAxis imagAxis := by
    simpa [Function.comp_def] using chartLevi_mix (pl x) (pl x) (l / b) 0 realAxis imagAxis
  have decomp :
      (C.atTime B a).spatialMatrix (fun y => l / b * ψ y) x =
        (1 - a / b) • C.background x +
          ((a - l) / b) • (C.atTime B b).background x +
          (l / b) • (C.atTime B b).spatialMatrix ψ x := by
    simp only [spatialMatrix, scale, atTime]
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ hb.ne']
    module
  rw [decomp]
  have lo := div_nonneg (sub_nonneg.mpr ha.1) hb.le
  have hi := sub_nonneg.mpr ((div_le_one hb).mpr ha.2)
  exact (((initial x).smul hi).add ((last x).smul lo)).add
    ((pos x).smul (div_nonneg hl hb.le))

variable [TopologicalSpace X]

/-- A nonpositive exhaustion with semipositive total form in the
chosen background. Smoothness is required on the regular locus. -/
structure IsChartPole (C : RegularMassChart X Y n) (ψ : X → ℝ) : Prop where
  continuous : Continuous ψ
  nonpos : ∀ x, ψ x ≤ 0
  compact : ∀ r, IsCompact {x | r ≤ ψ x}
  smooth : ∀ x, ContDiffAt ℝ ∞ (ψ ∘ C.chart x) 0
  positive : ∀ x, (C.spatialMatrix ψ x).PosSemidef

/-- Positive scaling preserves properness. The lower cutoff must be
strictly positive for this conclusion on a noncompact locus. -/
theorem IsChartPole.scale (p : (C.atTime B b).IsChartPole ψ)
    (initial : ∀ x, (C.background x).PosSemidef)
    (last : ∀ x, ((C.atTime B b).background x).PosSemidef)
    (hl : 0 < l) (ha : a ∈ Icc l b) :
    (C.atTime B a).IsChartPole (fun y => l / b * ψ y) := by
  have hb := (hl.trans_le ha.1).trans_le ha.2
  have h := div_pos hl hb
  refine ⟨continuous_const.mul p.continuous, fun x => mul_nonpos_of_nonneg_of_nonpos h.le
    (p.nonpos x), ?_, fun x => contDiffAt_const.mul (p.smooth x),
    spatialMatrix_scaled_pole initial last p.smooth p.positive hb hl.le ha⟩
  intro r
  simpa only [div_le_iff₀' h] using p.compact (r / (l / b))

end MeasureTheory.RegularMassChart
