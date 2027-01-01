/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseSystem
import RicciFlow.Analysis.ODE.InvariantBox
import RicciFlow.Analysis.ODE.CompactInvariant
import RicciFlow.Analysis.ODE.ScalarComparison
import Mathlib.Algebra.Order.Monoid.Prod

/-! # Actual global forward Bryant phase curves

The input is an actual admissible phase point. No local Bryant profile,
trajectory, invariant-region certificate or future bound is assumed.
-/
noncomputable section
open Set
open scoped ContDiff
namespace BryantPhase

/-- Actual face signs place the polynomial field in the positive tangent cone
of the initial-data rectangle, including all its edges and corners. -/
theorem field_mem_posTangentConeAt_rectangle {p q : ℝ × ℝ}
    (hX : p.1 ≤ 1 / 2) (hP : (field p).1 ≤ 0) (hq : q ∈ Icc (0, 0) p) :
    field q ∈ posTangentConeAt (Icc (0, 0) p) q := by
  apply ODEInvariant.mem_posTangentConeAt_Icc_prod hq
  · intro hx
    simp [field, hx, sq_nonneg]
  · intro hx
    have hsq := mul_self_le_mul_self hq.1.2 hq.2.2
    dsimp [field] at hP ⊢
    rw [hx]
    nlinarith
  · intro hy
    simp [field, hy]
  · intro _
    have hx0 : 0 ≤ q.1 := hq.1.1
    have hxl : q.1 ≤ 1 / 2 := hq.2.1.trans hX
    have hfac : 2 * q.1 ^ 2 - q.1 ≤ 0 := by
      have hh := mul_nonpos_of_nonneg_of_nonpos hx0 (show 2 * q.1 - 1 ≤ 0 by linarith)
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hq.1.2 hfac

/-- Every actual strict phase seed produces one genuine smooth solution for all
forward times, with its strict signs and initial energy bound preserved.
The smooth negative-time extension is not asserted to solve the original field. -/
theorem exists_forward_curve {p : ℝ × ℝ} (hXp : 0 < p.1) (hXl : p.1 < 1 / 2)
    (hYp : 0 < p.2) (hL : energy p < 1) (hP : (field p).1 < 0) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ContDiff ℝ ∞ γ ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt γ (field (γ t)) t ∧
        0 < (γ t).1 ∧ (γ t).1 < 1 / 2 ∧ 0 < (γ t).2 ∧
        (field (γ t)).1 < 0 ∧ energy (γ t) ≤ energy p ∧ energy (γ t) < 1 := by
  obtain ⟨γ, hγ0, hγsmooth, hγ⟩ := ODEInvariant.exists_forward_curve_in_compact
    (contDiff_field ∞) (K := Icc ((0, 0) : ℝ × ℝ) p) isCompact_Icc
    (convex_Icc _ _) (fun q hq => field_mem_posTangentConeAt_rectangle hXl.le hP.le hq)
    (p := p) ⟨⟨hXp.le, hYp.le⟩, le_rfl⟩
  let X : ℝ → ℝ := fun t => (γ t).1
  let Y : ℝ → ℝ := fun t => (γ t).2
  have hXc : Continuous X := continuous_fst.comp hγsmooth.continuous
  have hYc : Continuous Y := continuous_snd.comp hγsmooth.continuous
  have hXd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt X (field (X t, Y t)).1 t := by
    simpa [X, Y, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have hYd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Y (field (X t, Y t)).2 t := by
    simpa [X, Y, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
  have hXpos : ∀ t ∈ Ici (0 : ℝ), 0 < X t :=
    ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul
      (a := fun t => 2 * X t ^ 2 - 1) (u := X)
      (by fun_prop) hXc.continuousOn (by simpa [X, hγ0] using hXp)
      (fun t ht => hXd t ht.le) (by
        intro t _
        dsimp [field]
        nlinarith [sq_nonneg (Y t)])
  have hYpos : ∀ t ∈ Ici (0 : ℝ), 0 < Y t :=
    ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul
      (a := fun t => 2 * X t ^ 2 - X t) (u := Y)
      (by fun_prop) hYc.continuousOn (by simpa [Y, hγ0] using hYp)
      (fun t ht => hYd t ht.le) (by intro t _; dsimp [field]; nlinarith)
  have hYneg (t : ℝ) (ht : 0 ≤ t) : (field (X t, Y t)).2 < 0 := by
    have hx := hXpos t ht
    have hy := hYpos t ht
    have hxl : X t < 1 / 2 := (hγ t ht).1.2.1.trans_lt hXl
    have hf : 2 * X t ^ 2 - X t < 0 := by
      have hh := mul_neg_of_pos_of_neg hx (show 2 * X t - 1 < 0 by linarith)
      nlinarith
    exact mul_neg_of_pos_of_neg hy hf
  let P : ℝ → ℝ := fun t => (field (X t, Y t)).1
  have hPc : Continuous P := continuous_fst.comp
    ((contDiff_field ∞).continuous.comp (hXc.prodMk hYc))
  have hPd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt P
      ((6 * X t ^ 2 - 1) * P t + 2 * Y t * (field (X t, Y t)).2) t :=
    hasDerivAt_field_fst (hXd t ht) (hYd t ht)
  have hPpos : ∀ t ∈ Ici (0 : ℝ), 0 < -P t := by
    apply ODEComparison.pos_on_Ici_of_hasDerivAt_ge_mul
      (a := fun t => 6 * X t ^ 2 - 1) (u := fun t => -P t)
      (by fun_prop) hPc.neg.continuousOn
      (by dsimp [P, X, Y]; rw [hγ0]; exact neg_pos.mpr hP)
      (fun t ht => (hPd t ht.le).neg)
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hn : 2 * Y t * (field (X t, Y t)).2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hYpos t ht0]) (hYneg t ht0).le
    change (6 * X t ^ 2 - 1) * (-P t) ≤
      -((6 * X t ^ 2 - 1) * P t + 2 * Y t * (field (X t, Y t)).2)
    linarith
  refine ⟨γ, hγ0, hγsmooth, ?_⟩
  intro t ht
  have hmem := (hγ t ht).1
  have hx := hXpos t ht
  have hy := hYpos t ht
  have hpl : P t < 0 := neg_pos.mp (hPpos t ht)
  have he : energy (γ t) ≤ energy p := by
    have hx2 := mul_self_le_mul_self hmem.1.1 hmem.2.1
    have hy2 := mul_self_le_mul_self hmem.1.2 hmem.2.2
    dsimp [energy]
    nlinarith
  exact ⟨(hγ t ht).2, hx, hmem.2.1.trans_lt hXl, hy, hpl, he, he.trans_lt hL⟩

end BryantPhase
