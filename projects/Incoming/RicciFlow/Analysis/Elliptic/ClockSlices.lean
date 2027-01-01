/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularClock

/-! # Admissibility of every spatial slice of the cap -/

open Set MeasureTheory AddCircle

namespace Real

variable {Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {D : I → LeviMean Y} {f : Y → ℝ} {x : Y}

/-- Use the branch that attains the maximum at the center. The constant
branch costs no more than the background provided it is semipositive. -/
theorem HasMeanBoundAt.cap (h : HasMeanBoundAt D 0 x f)
    (pos : ∀ i, 0 ≤ (D i).background) (c k : ℝ) :
    HasMeanBoundAt D 0 x (fun y => max (f y - c) k) := by
  obtain ⟨U, hu, cf, test⟩ := h
  have cm : ContinuousOn (fun y => max (f y - c) k) U :=
    (cf.sub continuousOn_const).sup continuousOn_const
  refine ⟨U, hu, cm, fun i hi => ?_⟩
  let _ := (D i).prob
  have im := (D i).integrable (cm.mono hi)
  have fi := (D i).integrable (cf.mono hi)
  have left := integral_mono (fi.sub (integrable_const c)) im (fun y => le_max_left _ _)
  have right := integral_mono (integrable_const k) im (fun y => le_max_right _ _)
  simp only [Pi.sub_apply] at left
  rw [integral_sub fi (integrable_const c), integral_const, probReal_univ, one_smul] at left
  rw [integral_const, probReal_univ, one_smul] at right
  have old := test i hi
  simp only [LeviMean.Tests, zero_mul, add_zero] at old ⊢
  exact max_le (by linarith) (by linarith [pos i])

end Real

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {D : I → Real.LeviMean Y} {d : ℕ}
  {C : RegularMassChart X Y d} {v : X → ℝ → ℝ} {R A K : ℝ}

/-- Choose a representative for each coordinate. The spatial cap is
a constant translation followed by a maximum with another constant.
No spatial equation for the capped input is assumed. -/
theorem weakInput_torus {V : X → AddCircle (2 * R) × AddCircle (2 * R) → ℝ}
    (hr : 0 < R) (pos : ∀ i, 0 ≤ (D i).background)
    (old : ∀ r, C.HasWeakInput D (fun x => v x r))
    (same : ∀ x r, |r| ≤ R → ∀ q, V x (squareQuotient (2 * R) (r, q)) = Real.stripCap v A K x r)
    (z : AddCircle (2 * R) × AddCircle (2 * R)) : C.HasWeakInput D (fun x => V x z) := by
  let _ : Fact (0 < 2 * R) := ⟨by positivity⟩
  let r := (equivIco (2 * R) (-R) z.1).val
  let q := (equivIco (2 * R) (-R) z.2).val
  have rep : squareQuotient (2 * R) (r, q) = z := Prod.ext coe_equivIco coe_equivIco
  have mem : r ∈ Ico (-R) (-R + 2 * R) := (equivIco (2 * R) (-R) z.1).property
  have bound : |r| ≤ R := abs_le.mpr ⟨mem.1, by linarith [mem.2]⟩
  obtain ⟨f, cf, ext, weak⟩ := old r
  refine ⟨fun y => max (f y - 2 * A * r ^ 2) (-K), (cf.sub continuous_const).max continuous_const,
    funext fun x => ?_, fun y hy => (weak y hy).cap pos _ _⟩
  have eq := same x r bound q
  rw [rep, Real.stripCap, show v x r = f (C.inclusion x) from congrFun ext x] at eq
  exact eq

end MeasureTheory.RegularMassChart
