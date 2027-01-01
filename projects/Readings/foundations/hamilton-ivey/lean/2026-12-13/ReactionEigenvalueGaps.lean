/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Analysis.ODE.HamiltonIvey
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The gaps between the ordered eigenvalues of the normalized curvature reaction

The curvature operator counts twice sectional curvature. The rescaled fiber equation
is `A' = A + A² + adj A`. A single orthonormal basis diagonalizes the entire curve,
and the two signed eigenvalue gaps obey scalar linear equations on each closed
subinterval of its lifetime.
-/

set_option autoImplicit false

namespace RicciFlow.ReactionEigenvalueGaps

open Set MeasureTheory DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Topology Interval

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The integrating factor remains valid when the gap vanishes. -/
theorem gap_integrating_factor {a b : ℝ} (hab : a ≤ b) {gap coefficient : ℝ → ℝ}
    (hc : ContinuousOn coefficient (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt gap (coefficient t * gap t) (Icc a b) t) :
    gap b = gap a * Real.exp (∫ t in a..b, coefficient t) := by
  let B := fun t => ∫ x in a..t, coefficient x
  have hB : ContinuousOn B (Icc a b) := by
    simpa [B, uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' (hc.intervalIntegrable_of_Icc hab)
        (left_mem_uIcc : a ∈ uIcc a b))
  have hg : ContinuousOn gap (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  let y := fun t => gap t * Real.exp (-B t)
  have hy : ContinuousOn y (Icc a b) := hg.mul (Real.continuous_exp.comp_continuousOn hB.neg)
  have hzero (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt y 0 t := by
    have hmem := Icc_mem_nhds ht.1 ht.2
    have hsmall := hc.mono (Icc_subset_Icc le_rfl ht.2.le)
    have htB : HasDerivAt B (coefficient t) t :=
      intervalIntegral.integral_hasDerivAt_right (hsmall.intervalIntegrable_of_Icc ht.1.le)
        ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hc.continuousAt hmem)
    have hprod := ((hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hmem).mul htB.neg.exp
    convert hprod using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hy hzero
    (intervalIntegrable_const (c := (0 : ℝ)))
  have hfinal : gap b * Real.exp (-B b) = gap a := by
    simpa [y, B, sub_eq_zero] using hFTC.symm
  rw [Real.exp_neg, ← div_eq_mul_inv] at hfinal
  exact (div_eq_iff (Real.exp_ne_zero _)).mp hfinal
-- End of gap_integrating_factor

/-- One fixed eigenbasis and the two exact gap formulas on any compact subinterval. -/
theorem fixed_frame_gap_transport {A : ℝ → selfAdjoint (W →L[ℝ] W)} {J : Set ℝ} {t₀ : ℝ}
    (hdim : Module.finrank ℝ W = 3)
    (hA : IsIntegralCurveOn A (fun _ C => C + curvatureOperatorReactionSelfAdjoint3 C) J)
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ W, ∃ l m n : ℝ → ℝ,
      (∀ t ∈ J,
        LinearMap.toMatrix e.toBasis e.toBasis (A t : W →L[ℝ] W).toLinearMap =
          Matrix.diagonal ![l t, m t, n t] ∧ m t ≤ l t ∧ n t ≤ m t) ∧
      ∀ a ∈ J, ∀ b ∈ J, a ≤ b →
        (l b - m b = (l a - m a) * Real.exp (∫ t in a..b, 1 + l t + m t - n t)) ∧
        (m b - n b = (m a - n a) * Real.exp (∫ t in a..b, 1 + m t + n t - l t)) := by
  obtain ⟨e, l, m, n, h⟩ :=
    exists_orthonormalBasis_diagonal_of_normalized_curvature_reaction_ode hdim hA hJ ht₀
  refine ⟨e, l, m, n, fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1⟩, ?_⟩
  intro a ha b hb hab
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  have hl := fun t (ht : t ∈ Icc a b) => ((h t (hsub ht)).2.2.2.1).mono hsub
  have hm := fun t (ht : t ∈ Icc a b) => ((h t (hsub ht)).2.2.2.2.1).mono hsub
  have hn := fun t (ht : t ∈ Icc a b) => ((h t (hsub ht)).2.2.2.2.2).mono hsub
  have hlc : ContinuousOn l (Icc a b) := fun t ht => (hl t ht).continuousWithinAt
  have hmc : ContinuousOn m (Icc a b) := fun t ht => (hm t ht).continuousWithinAt
  have hnc : ContinuousOn n (Icc a b) := fun t ht => (hn t ht).continuousWithinAt
  constructor
  · apply gap_integrating_factor (gap := fun t => l t - m t)
      (coefficient := fun t => 1 + l t + m t - n t) hab
      (((continuousOn_const.add hlc).add hmc).sub hnc)
    intro t ht
    convert (hl t ht).sub (hm t ht) using 1
    ring
  · apply gap_integrating_factor (gap := fun t => m t - n t)
      (coefficient := fun t => 1 + m t + n t - l t) hab
      (((continuousOn_const.add hmc).add hnc).sub hlc)
    intro t ht
    convert (hm t ht).sub (hn t ht) using 1
    ring
-- End of fixed_frame_gap_transport

end RicciFlow.ReactionEigenvalueGaps
