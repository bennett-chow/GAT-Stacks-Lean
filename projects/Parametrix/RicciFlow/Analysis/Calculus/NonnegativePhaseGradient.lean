/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.QuadraticTaylorBound
import RicciFlow.Analysis.Calculus.FiniteJetBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Square-root first-derivative bounds for actual nonnegative C2 phases -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonnegative C2 function has the square-root derivative bound at the
center of any controlled ball, including at a zero of the function. -/
theorem norm_fderiv_le_sqrt_of_ball {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hnonneg : ∀ z ∈ U, 0 ≤ f z)
    {x : E} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hball : closedBall x δ ⊆ U) (hfirst : ‖fderiv ℝ f x‖ ≤ M)
    (hsecond : ∀ z ∈ closedBall x δ, ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) :
    ‖fderiv ℝ f x‖ ≤ (1 + M + M / δ) * Real.sqrt (f x) := by
  have hx : x ∈ U := hball (mem_closedBall_self hδ.le)
  have hfx : 0 ≤ f x := hnonneg x hx
  have hdiv : 0 ≤ M / δ := div_nonneg hM hδ.le
  by_cases hz : f x = 0
  · have hmin : IsLocalMin f x := by
      filter_upwards [hU.mem_nhds hx] with z hzu
      simpa only [hz] using hnonneg z hzu
    rw [hmin.fderiv_eq_zero, norm_zero, hz, Real.sqrt_zero, mul_zero]
  have hroot : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr (lt_of_le_of_ne hfx (Ne.symm hz))
  by_cases hsmall : Real.sqrt (f x) ≤ δ
  · let r := Real.sqrt (f x)
    have hr : 0 < r := hroot
    have hrsq : r ^ 2 = f x := Real.sq_sqrt hfx
    have hsub : closedBall x r ⊆ U := (closedBall_subset_closedBall hsmall).trans hball
    have hupper (v : E) (hv : ‖v‖ = 1) : fderiv ℝ f x v ≤ (1 + M) * r := by
      let y := x - r • v
      have hdiff : y - x = -(r • v) := by dsimp only [y]; abel
      have hnorm : ‖y - x‖ = r := by
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one]
      have hy : y ∈ closedBall x r := by
        simpa only [mem_closedBall, dist_eq_norm, hnorm] using le_rfl (a := r)
      have ht := norm_sub_linear_le_of_second_derivative_bound hU hf hr.le hM hsub
        (fun z hz => hsecond z (closedBall_subset_closedBall hsmall hz)) hy
      have hp : 0 ≤ f y := hnonneg y (hsub hy)
      rw [hnorm, Real.norm_eq_abs, hdiff, map_neg, map_smul, smul_eq_mul] at ht
      have ht' := (le_abs_self (f y - f x - -(r * fderiv ℝ f x v))).trans ht
      apply (mul_le_mul_iff_right₀ hr).mp
      nlinarith [hrsq]
    have hn : ‖fderiv ℝ f x‖ ≤ (1 + M) * r := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro v hv
      rw [Real.norm_eq_abs, abs_le]
      have hp := hupper v hv
      have hm := hupper (-v) (by simpa only [norm_neg] using hv)
      rw [map_neg] at hm
      exact ⟨by linarith, hp⟩
    exact hn.trans (by dsimp only [r]; nlinarith [Real.sqrt_nonneg (f x)])
  · have hlarge : δ ≤ Real.sqrt (f x) := (lt_of_not_ge hsmall).le
    have hc : M / δ * δ = M := div_mul_cancel₀ M hδ.ne'
    have hm := mul_le_mul_of_nonneg_left hlarge hdiv
    exact hfirst.trans (by nlinarith [Real.sqrt_nonneg (f x)])

/-- Nonnegativity and ordinary C2 regularity automatically give the precise
square-root first phase-jet bound on every compact core of an open domain. -/
theorem exists_compact_nonnegative_phase_gradient_bound [FiniteDimensional ℝ E]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f U) (hnonneg : ∀ z ∈ U, 0 ≤ f z) :
    ∃ C > 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * Real.sqrt (f x) := by
  obtain ⟨δ₀, hδ₀, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ₁, hδ₁, hcompact⟩ := hK.exists_isCompact_cthickening
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hc : IsCompact (cthickening δ K) :=
    hcompact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  have hsub : cthickening δ K ⊆ U := (cthickening_mono (min_le_left _ _) K).trans hδU
  obtain ⟨M, hM, hb⟩ := FiniteJetBounds.exists_common_jet_bound hU hc hsub 2 (fun _ : Unit => f)
    (fun _ => hf)
  refine ⟨1 + M + M / δ, by positivity, ?_⟩
  intro x hx
  rw [norm_iteratedFDeriv_one]
  have hball : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  apply norm_fderiv_le_sqrt_of_ball hU hf hnonneg hδ hM (hball.trans hsub)
  · simpa only [norm_iteratedFDeriv_one] using hb () 1 (by norm_num) x
      (self_subset_cthickening K hx)
  · exact fun z hz => hb () 2 le_rfl z (hball hz)

end RicciFlow.Analysis.Calculus
