/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.HessianContraction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A compact-cylinder maximum principle including the final time

The operator uses actual spatial Fréchet derivatives and a time derivative
within the closed interval. Its leading matrix is only positive semidefinite.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `derivWithin_nonneg_at_Icc_max` from private
`derivWithin_nonneg_at_interval_right_max` in
`Analysis/Parabolic/MaximumPrinciple/FirstContact.lean`. Changes: the right end point of `Icc s t`
is generalised to any point `t` of `Icc a b` with `a < t`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- The actual one-sided derivative at a maximum above the bottom is nonnegative,
including at the top of an arbitrary closed real interval. -/
theorem derivWithin_nonneg_at_Icc_max {ψ : ℝ → ℝ} {a b t : ℝ}
    (hmax : IsLocalMaxOn ψ (Icc a b) t) (ht : t ∈ Icc a b) (hat : a < t) :
    0 ≤ derivWithin ψ (Icc a b) t := by
  have hdir : a - t ∈ posTangentConeAt (Icc a b) t := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    rw [segment_symm, segment_eq_Icc hat.le]
    exact fun y hy => ⟨hy.1, hy.2.trans ht.2⟩
  have hnonpos := hmax.fderivWithin_nonpos hdir
  have hlin : (fderivWithin ℝ ψ (Icc a b) t) (a - t) =
      (a - t) * derivWithin ψ (Icc a b) t := by
    rw [← fderivWithin_derivWithin]
    simpa [smul_eq_mul] using
      (fderivWithin ℝ ψ (Icc a b) t).map_smul (a - t) (1 : ℝ)
  rw [hlin] at hnonpos
  exact nonneg_of_mul_nonpos_right hnonpos (sub_neg.mpr hat)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The nondivergence parabolic operator with no zeroth-order term. All
coefficients contract the actual derivatives of the same scalar function. -/
def cylinderOperator (a b : ℝ) (e : ι → E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (w : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  derivWithin (fun s => w s x) (Icc a b) t -
    (∑ i, ∑ j, A t x i j * fderiv ℝ (fderiv ℝ (w t)) x (e i) (e j)) -
    fderiv ℝ (w t) x (drift t x)

/-- Maximum principle on any compact spatial set. The coefficient matrix may
be degenerate and time differentiability is required only within the closed
interval, so the conclusion includes the available final time. -/
theorem compact_cylinder_maximum_principle
    {a b : ℝ} {K : Set E} (hK : IsCompact K)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (w : ℝ → E → ℝ)
    (hw : ContinuousOn (fun p : ℝ × E => w p.1 p.2) (Icc a b ×ˢ K))
    (hbottom : ∀ x ∈ K, w a x ≤ 0)
    (hlateral : ∀ t ∈ Icc a b, ∀ x ∈ frontier K, w t x ≤ 0)
    (htime : ∀ t ∈ Ioc a b, ∀ x ∈ interior K,
      DifferentiableWithinAt ℝ (fun s => w s x) (Icc a b) t)
    (hspace : ∀ t ∈ Ioc a b, ∀ x ∈ interior K, ContDiffAt ℝ 2 (w t) x)
    (hA : ∀ t ∈ Ioc a b, ∀ x ∈ interior K, (A t x).PosSemidef)
    (hsub : ∀ t ∈ Ioc a b, ∀ x ∈ interior K,
      cylinderOperator a b e A drift w t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, w t x ≤ 0 := by
  have hbarrier : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc a b, ∀ x ∈ K,
      w t x - ε * (t - a) ≤ 0 := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    obtain ⟨tb, htb, xb, hxb, hbad⟩ := hnot
    let Φ : ℝ × E → ℝ := fun p => w p.1 p.2 - ε * (p.1 - a)
    have hΦ : ContinuousOn Φ (Icc a b ×ˢ K) :=
      hw.sub (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
    obtain ⟨⟨t, x⟩, htx, hmax⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨(tb, xb), htb, hxb⟩ hΦ
    have ht : t ∈ Icc a b := htx.1
    have hx : x ∈ K := htx.2
    have hpos : 0 < Φ (t, x) := lt_of_lt_of_le hbad
      (hmax (show (tb, xb) ∈ Icc a b ×ˢ K from ⟨htb, hxb⟩))
    have hat : a < t := by
      have hne : t ≠ a := by
        intro heq
        have hb := hbottom x hx
        simp only [Φ, heq, sub_self, mul_zero, sub_zero] at hpos
        linarith
      exact lt_of_le_of_ne ht.1 (Ne.symm hne)
    have hti : t ∈ Ioc a b := ⟨hat, ht.2⟩
    have hxi : x ∈ interior K := by
      apply (mem_interior_iff_notMem_frontier hx).mpr
      intro hfront
      have hl := hlateral t ht x hfront
      have heps : 0 ≤ ε * (t - a) := mul_nonneg hε.le (sub_nonneg.mpr ht.1)
      dsimp [Φ] at hpos
      linarith
    have htime_max : IsMaxOn (fun s => w s x - ε * (s - a)) (Icc a b) t := by
      intro s hs
      exact hmax (show (s, x) ∈ Icc a b ×ˢ K from ⟨hs, hx⟩)
    have hdnonneg := derivWithin_nonneg_at_Icc_max htime_max.isLocalMaxOn ht hat
    have huniq := (uniqueDiffOn_Icc (hat.trans_le ht.2)).uniqueDiffWithinAt ht
    have hlinear : DifferentiableWithinAt ℝ (fun s : ℝ => ε * (s - a)) (Icc a b) t :=
      (differentiableWithinAt_id.sub_const a).const_mul ε
    have hderiv : derivWithin (fun s => w s x - ε * (s - a)) (Icc a b) t =
        derivWithin (fun s => w s x) (Icc a b) t - ε := by
      rw [derivWithin_fun_sub (htime t hti x hxi) hlinear]
      have he : derivWithin (fun s : ℝ => ε * (s - a)) (Icc a b) t = ε := by
        simpa using (((hasDerivAt_id t).sub_const a).const_mul ε).hasDerivWithinAt.derivWithin huniq
      rw [he]
    rw [hderiv] at hdnonneg
    have hspatial : IsLocalMax (w t) x := by
      unfold IsLocalMax IsMaxFilter
      have hKn : K ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hxi) interior_subset
      filter_upwards [hKn] with y hy
      have hm := hmax (show (t, y) ∈ Icc a b ×ˢ K from ⟨ht, hy⟩)
      dsimp [Φ] at hm
      linarith
    have hhess := hessian_contraction_nonpos_at_localMax
      (hspace t hti x hxi) hspatial (A t x) (hA t hti x hxi) e
    have hineq := hsub t hti x hxi
    unfold cylinderOperator at hineq
    rw [hspatial.fderiv_eq_zero, _root_.zero_apply] at hineq
    linarith
  intro t ht x hx
  by_contra hnot
  have hwpos : 0 < w t x := lt_of_not_ge hnot
  by_cases heq : t = a
  · exact not_lt_of_ge (by simpa [heq] using hbottom x hx) hwpos
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm heq)
  let ε := w t x / (2 * (t - a))
  have hε : 0 < ε := div_pos hwpos (mul_pos two_pos (sub_pos.mpr hat))
  have h := hbarrier ε hε t ht x hx
  have he : ε * (t - a) = w t x / 2 := by
    dsimp [ε]
    field_simp [sub_ne_zero.mpr heq]
  rw [he] at h
  linarith

/-- Revision 48 maximum principle on an actual closed Euclidean ball and closed
real time interval, with the canonical coordinate directions. -/
theorem euclidean_cylinder_maximum_principle
    {n : ℕ} {a b r : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (hr : 0 < r)
    (A : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (drift : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => w p.1 p.2)
      (Icc a b ×ˢ Metric.closedBall x₀ r))
    (hbottom : ∀ x ∈ Metric.closedBall x₀ r, w a x ≤ 0)
    (hlateral : ∀ t ∈ Icc a b, ∀ x ∈ Metric.sphere x₀ r, w t x ≤ 0)
    (htime : ∀ t ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ r,
      DifferentiableWithinAt ℝ (fun s => w s x) (Icc a b) t)
    (hspace : ∀ t ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ 2 (w t) x)
    (hA : ∀ t ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ r, (A t x).PosSemidef)
    (hsub : ∀ t ∈ Ioc a b, ∀ x ∈ Metric.ball x₀ r,
      cylinderOperator a b (EuclideanSpace.basisFun (Fin n) ℝ) A drift w t x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ Metric.closedBall x₀ r, w t x ≤ 0 := by
  apply compact_cylinder_maximum_principle (isCompact_closedBall x₀ r)
    (EuclideanSpace.basisFun (Fin n) ℝ) A drift w hw hbottom
  · simpa only [frontier_closedBall x₀ hr.ne'] using hlateral
  · simpa only [interior_closedBall x₀ hr.ne'] using htime
  · simpa only [interior_closedBall x₀ hr.ne'] using hspace
  · simpa only [interior_closedBall x₀ hr.ne'] using hA
  · simpa only [interior_closedBall x₀ hr.ne'] using hsub

end RicciFlow.Analysis.Parabolic.LocalCylinder
