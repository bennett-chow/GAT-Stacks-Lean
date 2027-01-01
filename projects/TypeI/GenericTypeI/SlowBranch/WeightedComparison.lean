/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09
import DifferentialGeometry.Geometry.Operator.Family.Basic
import DifferentialGeometry.Geometry.Operator.Cylinder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proof of the fixed-tube weighted comparison lemma (Section 9, line 7822)

This file proves `GenericTypeI.Sec09WeightedComparisonFixedTubeStatement`
(`paper/generic-type-i.tex`, lines 7822–7833, Lemma `fixed-tube-scalar-barriers`)
unconditionally using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof constructs the explicit Gaussian initial barrier and time-shifted lateral heat barriers,
applies a compact 1D parabolic maximum principle on `[0, u₁] × [-R, R]` after an exponential
damping factor `exp(-γ u)`, and passes to the limit as the strictness and shift parameters
tend to `0⁺`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace GenericTypeI

private lemma hasDerivAt_eq_zero_and_second_nonpos_of_localMax
    {f df : ℝ → ℝ} {a b x₀ d2 : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (hmax : ∀ x ∈ Set.Ioo a b, f x ≤ f x₀)
    (hdf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (df x) x)
    (hd2 : HasDerivAt df d2 x₀) :
    df x₀ = 0 ∧ d2 ≤ 0 := by
  have hloc : IsLocalMax f x₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
    exact hmax x hx
  have h1 : df x₀ = 0 := hloc.hasDerivAt_eq_zero (hdf x₀ hx₀)
  refine ⟨h1, ?_⟩
  by_contra hpos
  push Not at hpos
  have htend := hd2.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (df (x₀ + t) - df x₀) :=
    htend.eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min (r / 2) ((b - x₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hx₀.2))
  have hxb : x₀ + δ < b := by
    have : δ ≤ (b - x₀) / 2 := min_le_right _ _
    linarith [hx₀.2]
  have hmem_Icc : ∀ y ∈ Set.Icc x₀ (x₀ + δ), y ∈ Set.Ioo a b := fun y hy =>
    ⟨lt_of_lt_of_le hx₀.1 hy.1, lt_of_le_of_lt hy.2 hxb⟩
  have hcont : ContinuousOn f (Set.Icc x₀ (x₀ + δ)) := fun y hy =>
    (hdf y (hmem_Icc y hy)).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo x₀ (x₀ + δ), HasDerivAt f (df y) y := fun y hy =>
    hdf y (hmem_Icc y ⟨hy.1.le, hy.2.le⟩)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f df (by linarith) hcont hderiv
  have ht_pos : 0 < c - x₀ := sub_pos.mpr hc.1
  have ht_lt : c - x₀ < r := by
    have h1' : c - x₀ < δ := by linarith [hc.2]
    have h2' : δ ≤ r / 2 := min_le_left _ _
    linarith
  have hdist : dist (c - x₀) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt
  have hslope_df : 0 < (c - x₀)⁻¹ • (df (x₀ + (c - x₀)) - df x₀) := hr hdist ht_pos
  have hdf_c_pos : 0 < df c := by
    simp only [smul_eq_mul, add_sub_cancel, h1, sub_zero] at hslope_df
    nlinarith [inv_pos.mpr ht_pos]
  have hle : f (x₀ + δ) ≤ f x₀ := hmax (x₀ + δ) (hmem_Icc (x₀ + δ) ⟨by linarith, le_rfl⟩)
  have hdiv_nonpos : (f (x₀ + δ) - f x₀) / (x₀ + δ - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma time_deriv_nonneg_of_maxOn_Icc
    {f : ℝ → ℝ} {u₁ u₀ du : ℝ}
    (hu₀ : u₀ ∈ Set.Ioc 0 u₁)
    (hmax : ∀ u ∈ Set.Icc 0 u₁, f u ≤ f u₀)
    (hdu : HasDerivAt f du u₀) :
    0 ≤ du := by
  have htend := hdu.tendsto_slope_zero_left
  have hnonneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ t⁻¹ • (f (u₀ + t) - f u₀) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hu₀.1)] with t ht hneg
    have hmem : u₀ + t ∈ Set.Icc 0 u₁ := by
      refine ⟨by linarith [Set.mem_Ioi.mp ht], by linarith [hu₀.2, Set.mem_Iio.mp hneg]⟩
    have hnum : f (u₀ + t) - f u₀ ≤ 0 := sub_nonpos.mpr (hmax (u₀ + t) hmem)
    have hinv : t⁻¹ < 0 := inv_lt_zero.mpr (Set.mem_Iio.mp hneg)
    rw [smul_eq_mul]
    nlinarith
  exact ge_of_tendsto htend hnonneg

/-- Compact 1D parabolic maximum principle on `[0, u₁] × [-R, R]` with positive zero-order
damping `μ > 0`. -/
private lemma parabolic_max_principle_1d
    {R u₁ α b μ : ℝ} (hR : 0 < R) (hu₁ : 0 < u₁) (hα : 0 < α) (hμ : 0 < μ)
    {Φ Φu Φx Φxx : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R))
    (hdu : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R, HasDerivAt (fun s => Φ s x) (Φu u x) u)
    (hdx : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R, HasDerivAt (fun y => Φ u y) (Φx u x) x)
    (hdxx : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R, HasDerivAt (fun y => Φx u y) (Φxx u x) x)
    (hpde : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R,
      Φu u x - α * Φxx u x - b * Φx u x + μ * Φ u x < 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R, Φ 0 x ≤ 0)
    (hlat : ∀ u ∈ Set.Icc 0 u₁, Φ u (-R) ≤ 0 ∧ Φ u R ≤ 0) :
    ∀ u ∈ Set.Icc 0 u₁, ∀ x ∈ Set.Icc (-R) R, Φ u x ≤ 0 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) u₁ ×ˢ Set.Icc (-R) R) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) u₁ ×ˢ Set.Icc (-R) R).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hu₁.le⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨u₀, x₀⟩, ⟨hu₀_mem, hx₀_mem⟩, hmax₀⟩ := hcomp.exists_isMaxOn hne hcont
  change u₀ ∈ Set.Icc 0 u₁ at hu₀_mem
  change x₀ ∈ Set.Icc (-R) R at hx₀_mem
  rw [isMaxOn_iff] at hmax₀
  intro u hu x hx
  have hle_max : Φ u x ≤ Φ u₀ x₀ := hmax₀ (u, x) ⟨hu, hx⟩
  by_contra hgt
  push Not at hgt
  have hpos₀ : 0 < Φ u₀ x₀ := lt_of_lt_of_le hgt hle_max
  have hu₀_pos : 0 < u₀ := by
    rcases lt_or_eq_of_le hu₀_mem.1 with hlt | heq
    · exact hlt
    · exfalso
      have := hinit x₀ hx₀_mem
      rw [← heq] at hpos₀
      linarith
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-R) R := by
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le hx₀_mem.1 with hlt | heq
      · exact hlt
      · exfalso
        have := (hlat u₀ hu₀_mem).1
        rw [← heq] at hpos₀
        linarith
    · rcases lt_or_eq_of_le hx₀_mem.2 with hlt | heq
      · exact hlt
      · exfalso
        have := (hlat u₀ hu₀_mem).2
        rw [heq] at hpos₀
        linarith
  have hu₀_Ioc : u₀ ∈ Set.Ioc 0 u₁ := ⟨hu₀_pos, hu₀_mem.2⟩
  have hΦu_nonneg : 0 ≤ Φu u₀ x₀ :=
    time_deriv_nonneg_of_maxOn_Icc hu₀_Ioc
      (fun s hs => hmax₀ (s, x₀) ⟨hs, hx₀_mem⟩)
      (hdu u₀ hu₀_Ioc x₀ hx₀_Ioo)
  have ⟨hΦx_zero, hΦxx_nonpos⟩ :=
    hasDerivAt_eq_zero_and_second_nonpos_of_localMax hx₀_Ioo
      (fun y hy => hmax₀ (u₀, y) ⟨hu₀_mem, ⟨hy.1.le, hy.2.le⟩⟩)
      (fun y hy => hdx u₀ hu₀_Ioc y hy)
      (hdxx u₀ hu₀_Ioc x₀ hx₀_Ioo)
  have hstrict := hpde u₀ hu₀_Ioc x₀ hx₀_Ioo
  have hμpos : 0 < μ * Φ u₀ x₀ := mul_pos hμ hpos₀
  have hαnonneg : 0 ≤ -α * Φxx u₀ x₀ := by nlinarith
  rw [hΦx_zero] at hstrict
  linarith

/-- Quadratic completion-of-the-square inequality used by both barriers. -/
private lemma quad_complete_square_lower
    {α αstar P b B q : ℝ} (hαstar : α ≤ αstar) (hP : αstar < P) (hb : |b| ≤ B) :
    -(B ^ 2 / (4 * (P - αstar))) ≤ (P - α) * q ^ 2 - b * q := by
  have hPa : 0 < P - αstar := sub_pos.mpr hP
  have h1 : (P - αstar) * q ^ 2 ≤ (P - α) * q ^ 2 := by
    have : P - αstar ≤ P - α := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg q)
  have h2 : -b * q ≥ -(B * |q|) := by
    have habs : |b * q| ≤ B * |q| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg q)
    linarith [(abs_le.mp habs).2]
  have hsq : 0 ≤ (P - αstar) * (|q| - B / (2 * (P - αstar))) ^ 2 :=
    mul_nonneg hPa.le (sq_nonneg _)
  have hident :
      (P - αstar) * q ^ 2 - B * |q| + B ^ 2 / (4 * (P - αstar)) =
        (P - αstar) * (|q| - B / (2 * (P - αstar))) ^ 2 := by
    have hPa_ne : P - αstar ≠ 0 := hPa.ne'
    have hsq_abs : |q| ^ 2 = q ^ 2 := sq_abs q
    rw [← hsq_abs]
    field_simp [hPa_ne]
    ring
  linarith

/-- The Gaussian initial barrier `W₁(u, x)`. -/
private def gaussBarrier (A Cbar D0 P u x : ℝ) : ℝ :=
  A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt (D0 - 4 * P * u)) *
    Real.exp (x ^ 2 / (D0 - 4 * P * u))

private lemma gaussBarrier_eq_sqrt_div {A Cbar D0 P u x : ℝ}
    (hD0 : 0 < D0) :
    gaussBarrier A Cbar D0 P u x =
      A * Real.exp (Cbar * u) * Real.sqrt (D0 / (D0 - 4 * P * u)) *
        Real.exp (x ^ 2 / (D0 - 4 * P * u)) := by
  unfold gaussBarrier
  rw [Real.sqrt_div hD0.le]

private lemma gaussBarrier_hasDerivAt_u
    {A Cbar D0 P u x : ℝ} (hDu : 0 < D0 - 4 * P * u) :
    HasDerivAt (fun s => gaussBarrier A Cbar D0 P s x)
      ((Cbar + 2 * P / (D0 - 4 * P * u) + 4 * P * x ^ 2 / (D0 - 4 * P * u) ^ 2) *
        gaussBarrier A Cbar D0 P u x) u := by
  set D : ℝ := D0 - 4 * P * u
  have hD_ne : D ≠ 0 := hDu.ne'
  have hsqrt_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDu).ne'
  have hD_deriv : HasDerivAt (fun s => D0 - 4 * P * s) (-4 * P) u := by
    have := ((hasDerivAt_id u).const_mul (4 * P)).const_sub D0
    simpa [mul_one] using this
  have hsqrt_deriv : HasDerivAt (fun s => Real.sqrt (D0 - 4 * P * s))
      ((2 * Real.sqrt D)⁻¹ * (-4 * P)) u := by
    have h1 := (Real.hasDerivAt_sqrt hD_ne).comp u hD_deriv
    simpa [Function.comp_def, D] using h1
  have hquot_deriv : HasDerivAt (fun s => Real.sqrt D0 / Real.sqrt (D0 - 4 * P * s))
      (-(Real.sqrt D0 * ((2 * Real.sqrt D)⁻¹ * (-4 * P))) / (Real.sqrt D) ^ 2) u := by
    have h := ((hsqrt_deriv.inv hsqrt_ne).const_mul (Real.sqrt D0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => div_eq_mul_inv (Real.sqrt D0) _)
    refine h.congr_deriv ?_
    ring
  have hexp1 : HasDerivAt (fun s => A * Real.exp (Cbar * s))
      (A * (Real.exp (Cbar * u) * Cbar)) u := by
    have h1 : HasDerivAt (fun s => Cbar * s) Cbar u := by
      simpa using (hasDerivAt_id u).const_mul Cbar
    exact (h1.exp).const_mul A
  have hexp2_arg : HasDerivAt (fun s => x ^ 2 / (D0 - 4 * P * s))
      (-(x ^ 2 * (-4 * P)) / D ^ 2) u := by
    have h := ((hD_deriv.inv hD_ne).const_mul (x ^ 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => div_eq_mul_inv (x ^ 2) _)
    refine h.congr_deriv ?_
    ring
  have hexp2 : HasDerivAt (fun s => Real.exp (x ^ 2 / (D0 - 4 * P * s)))
      (Real.exp (x ^ 2 / D) * (-(x ^ 2 * (-4 * P)) / D ^ 2)) u :=
    hexp2_arg.exp
  have hprod := (hexp1.mul hquot_deriv).mul hexp2
  refine hprod.congr_deriv ?_
  have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hDu.le
  unfold gaussBarrier
  change (A * (Real.exp (Cbar * u) * Cbar) * (Real.sqrt D0 / Real.sqrt D) +
      A * Real.exp (Cbar * u) *
        (-(Real.sqrt D0 * ((2 * Real.sqrt D)⁻¹ * (-4 * P))) / Real.sqrt D ^ 2)) *
      Real.exp (x ^ 2 / D) +
    A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt D) *
      (Real.exp (x ^ 2 / D) * (-(x ^ 2 * (-4 * P)) / D ^ 2)) =
    (Cbar + 2 * P / D + 4 * P * x ^ 2 / D ^ 2) *
      (A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt D) * Real.exp (x ^ 2 / D))
  rw [hsq]
  field_simp [hD_ne, hsqrt_ne]
  ring

private lemma gaussBarrier_hasDerivAt_x
    {A Cbar D0 P u x : ℝ} :
    HasDerivAt (fun y => gaussBarrier A Cbar D0 P u y)
      ((2 * x / (D0 - 4 * P * u)) * gaussBarrier A Cbar D0 P u x) x := by
  set D : ℝ := D0 - 4 * P * u
  have harg : HasDerivAt (fun y => y ^ 2 / D) (2 * x / D) x := by
    simpa using (hasDerivAt_pow 2 x).div_const D
  have hexp : HasDerivAt (fun y => Real.exp (y ^ 2 / D))
      (Real.exp (x ^ 2 / D) * (2 * x / D)) x := harg.exp
  have hfull := hexp.const_mul
    (A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt D))
  refine hfull.congr_deriv ?_
  unfold gaussBarrier
  change A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt D) *
      (Real.exp (x ^ 2 / D) * (2 * x / D)) =
    2 * x / D * (A * Real.exp (Cbar * u) * (Real.sqrt D0 / Real.sqrt D) * Real.exp (x ^ 2 / D))
  ring

private lemma gaussBarrier_hasDerivAt_xx
    {A Cbar D0 P u x : ℝ} :
    HasDerivAt (fun y => (2 * y / (D0 - 4 * P * u)) * gaussBarrier A Cbar D0 P u y)
      ((2 / (D0 - 4 * P * u) + 4 * x ^ 2 / (D0 - 4 * P * u) ^ 2) *
        gaussBarrier A Cbar D0 P u x) x := by
  set D : ℝ := D0 - 4 * P * u
  have hf : HasDerivAt (fun y => 2 * y / D) (2 / D) x := by
    have h1 : HasDerivAt (fun y => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact h1.div_const D
  have hprod := hf.mul (gaussBarrier_hasDerivAt_x (A := A) (Cbar := Cbar) (D0 := D0) (P := P)
    (u := u) (x := x))
  refine hprod.congr_deriv ?_
  change 2 / D * gaussBarrier A Cbar D0 P u x +
      2 * x / D * (2 * x / D * gaussBarrier A Cbar D0 P u x) =
    (2 / D + 4 * x ^ 2 / D ^ 2) * gaussBarrier A Cbar D0 P u x
  ring

private lemma gaussBarrier_supersol
    {α αstar P b c A D0 B u x : ℝ}
    (hαstar : α ≤ αstar) (hP : αstar < P) (hA : 0 < A)
    (hb : |b| ≤ B) (hDu : 0 < D0 - 4 * P * u) :
    let Cbar : ℝ := max 0 (c + B ^ 2 / (4 * (P - αstar)))
    let W := gaussBarrier A Cbar D0 P u x
    0 ≤ (Cbar + 2 * P / (D0 - 4 * P * u) + 4 * P * x ^ 2 / (D0 - 4 * P * u) ^ 2) * W -
      α * ((2 / (D0 - 4 * P * u) + 4 * x ^ 2 / (D0 - 4 * P * u) ^ 2) * W) -
      b * ((2 * x / (D0 - 4 * P * u)) * W) - c * W := by
  intro Cbar W
  set D : ℝ := D0 - 4 * P * u
  have hW_nonneg : 0 ≤ W := by
    dsimp [W, gaussBarrier]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
  have hcoeff :
      0 ≤ (Cbar - c) + 2 * (P - α) / D +
        ((P - α) * (2 * x / D) ^ 2 - b * (2 * x / D)) := by
    have h1 : c + B ^ 2 / (4 * (P - αstar)) ≤ Cbar := le_max_right _ _
    have h2 : 0 ≤ 2 * (P - α) / D := by
      exact div_nonneg (by linarith) hDu.le
    have h3 := quad_complete_square_lower (q := 2 * x / D) hαstar hP hb
    linarith
  have hrew :
      (Cbar + 2 * P / D + 4 * P * x ^ 2 / D ^ 2) * W -
        α * ((2 / D + 4 * x ^ 2 / D ^ 2) * W) -
        b * ((2 * x / D) * W) - c * W =
      ((Cbar - c) + 2 * (P - α) / D +
        ((P - α) * (2 * x / D) ^ 2 - b * (2 * x / D))) * W := by
    ring
  rw [hrew]
  exact mul_nonneg hcoeff hW_nonneg

/-- Single-sided shifted lateral barrier `exp(-(R - s * x)² / (4 P (u + δ)))` with `s ∈ {1, -1}`. -/
private def latTerm (R P δ s u x : ℝ) : ℝ :=
  Real.exp (-((R - s * x) ^ 2) / (4 * P * (u + δ)))

private lemma latTerm_hasDerivAt_u
    {R P δ s u x : ℝ} (hP : 0 < P) (hτ : 0 < u + δ) :
    HasDerivAt (fun t => latTerm R P δ s t x)
      (((R - s * x) ^ 2 / (4 * P * (u + δ) ^ 2)) * latTerm R P δ s u x) u := by
  set τ : ℝ := u + δ
  set y : ℝ := R - s * x
  have hP_ne : P ≠ 0 := hP.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hden : HasDerivAt (fun t => 4 * P * (t + δ)) (4 * P) u := by
    have h1 : HasDerivAt (fun t => t + δ) 1 u := (hasDerivAt_id u).add_const δ
    simpa using h1.const_mul (4 * P)
  have harg : HasDerivAt (fun t => -(y ^ 2) / (4 * P * (t + δ)))
      (-(-(y ^ 2) * (4 * P)) / (4 * P * τ) ^ 2) u := by
    have hne : 4 * P * τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hP_ne) hτ_ne
    have h := ((hden.inv hne).const_mul (-(y ^ 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => div_eq_mul_inv (-(y ^ 2)) _)
    refine h.congr_deriv ?_
    ring
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  unfold latTerm
  change Real.exp (-(y ^ 2) / (4 * P * τ)) * (-(-(y ^ 2) * (4 * P)) / (4 * P * τ) ^ 2) =
    y ^ 2 / (4 * P * τ ^ 2) * Real.exp (-(y ^ 2) / (4 * P * τ))
  field_simp [hP_ne, hτ_ne]

private lemma latTerm_hasDerivAt_x
    {R P δ s u x : ℝ} :
    HasDerivAt (fun z => latTerm R P δ s u z)
      ((s * (R - s * x) / (2 * P * (u + δ))) * latTerm R P δ s u x) x := by
  set τ : ℝ := u + δ
  have hlin : HasDerivAt (fun z => R - s * z) (-s) x := by
    have h1 : HasDerivAt (fun z => s * z) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    exact h1.const_sub R
  have hsq : HasDerivAt (fun z => (R - s * z) ^ 2) (2 * (R - s * x) * (-s)) x := by
    have h := hlin.pow 2
    have heq : ((fun z => R - s * z) ^ 2) = (fun z => (R - s * z) ^ 2) := rfl
    rw [heq] at h
    refine h.congr_deriv ?_
    ring
  have harg : HasDerivAt (fun z => -((R - s * z) ^ 2) / (4 * P * τ))
      (-(2 * (R - s * x) * (-s)) / (4 * P * τ)) x := (hsq.neg).div_const (4 * P * τ)
  have hexp := harg.exp
  refine hexp.congr_deriv ?_
  unfold latTerm
  change Real.exp (-((R - s * x) ^ 2) / (4 * P * τ)) *
      (-(2 * (R - s * x) * (-s)) / (4 * P * τ)) =
    s * (R - s * x) / (2 * P * τ) * Real.exp (-((R - s * x) ^ 2) / (4 * P * τ))
  ring

private lemma latTerm_hasDerivAt_xx
    {R P δ s u x : ℝ} (hs : s ^ 2 = 1) :
    HasDerivAt (fun z => (s * (R - s * z) / (2 * P * (u + δ))) * latTerm R P δ s u z)
      ((-1 / (2 * P * (u + δ)) + (R - s * x) ^ 2 / (4 * P ^ 2 * (u + δ) ^ 2)) *
        latTerm R P δ s u x) x := by
  set τ : ℝ := u + δ
  have hlin : HasDerivAt (fun z => s * (R - s * z)) (-(s ^ 2)) x := by
    have h1 : HasDerivAt (fun z => R - s * z) (-s) x := by
      have h0 : HasDerivAt (fun z => s * z) s x := by
        simpa using (hasDerivAt_id x).const_mul s
      exact h0.const_sub R
    simpa [sq, mul_neg] using h1.const_mul s
  have hf : HasDerivAt (fun z => s * (R - s * z) / (2 * P * τ)) (-(s ^ 2) / (2 * P * τ)) x :=
    hlin.div_const (2 * P * τ)
  have hprod := hf.mul (latTerm_hasDerivAt_x (R := R) (P := P) (δ := δ) (s := s) (u := u) (x := x))
  refine hprod.congr_deriv ?_
  change -(s ^ 2) / (2 * P * τ) * latTerm R P δ s u x +
      s * (R - s * x) / (2 * P * τ) *
        (s * (R - s * x) / (2 * P * τ) * latTerm R P δ s u x) =
    (-1 / (2 * P * τ) + (R - s * x) ^ 2 / (4 * P ^ 2 * τ ^ 2)) * latTerm R P δ s u x
  calc
    -(s ^ 2) / (2 * P * τ) * latTerm R P δ s u x +
        s * (R - s * x) / (2 * P * τ) *
          (s * (R - s * x) / (2 * P * τ) * latTerm R P δ s u x)
      = (-(s ^ 2) / (2 * P * τ) +
          s ^ 2 * (R - s * x) ^ 2 / (4 * P ^ 2 * τ ^ 2)) * latTerm R P δ s u x := by ring
    _ = (-1 / (2 * P * τ) + (R - s * x) ^ 2 / (4 * P ^ 2 * τ ^ 2)) *
          latTerm R P δ s u x := by rw [hs]; ring

/-- Scaled shifted lateral barrier `M * exp(Cbar * u) * latTerm R P δ s u x`. -/
private def scaledLatTerm (M Cbar R P δ s u x : ℝ) : ℝ :=
  M * Real.exp (Cbar * u) * latTerm R P δ s u x

private lemma scaledLatTerm_hasDerivAt_u
    {M Cbar R P δ s u x : ℝ} (hP : 0 < P) (hτ : 0 < u + δ) :
    HasDerivAt (fun t => scaledLatTerm M Cbar R P δ s t x)
      ((Cbar + (R - s * x) ^ 2 / (4 * P * (u + δ) ^ 2)) *
        scaledLatTerm M Cbar R P δ s u x) u := by
  have h1 : HasDerivAt (fun t => M * Real.exp (Cbar * t))
      (M * (Real.exp (Cbar * u) * Cbar)) u := by
    have h0 : HasDerivAt (fun t => Cbar * t) Cbar u := by
      simpa using (hasDerivAt_id u).const_mul Cbar
    exact (h0.exp).const_mul M
  have hprod := h1.mul (latTerm_hasDerivAt_u (R := R) (P := P) (δ := δ) (s := s) (u := u) (x := x)
    hP hτ)
  refine hprod.congr_deriv ?_
  unfold scaledLatTerm
  ring

private lemma scaledLatTerm_hasDerivAt_x
    {M Cbar R P δ s u x : ℝ} :
    HasDerivAt (fun z => scaledLatTerm M Cbar R P δ s u z)
      ((s * (R - s * x) / (2 * P * (u + δ))) * scaledLatTerm M Cbar R P δ s u x) x := by
  have h := (latTerm_hasDerivAt_x (R := R) (P := P) (δ := δ) (s := s) (u := u) (x := x)).const_mul
    (M * Real.exp (Cbar * u))
  refine h.congr_deriv ?_
  unfold scaledLatTerm
  ring

private lemma scaledLatTerm_hasDerivAt_xx
    {M Cbar R P δ s u x : ℝ} (hs : s ^ 2 = 1) :
    HasDerivAt
      (fun z => (s * (R - s * z) / (2 * P * (u + δ))) * scaledLatTerm M Cbar R P δ s u z)
      ((-1 / (2 * P * (u + δ)) + (R - s * x) ^ 2 / (4 * P ^ 2 * (u + δ) ^ 2)) *
        scaledLatTerm M Cbar R P δ s u x) x := by
  have h := (latTerm_hasDerivAt_xx (R := R) (P := P) (δ := δ) (s := s) (u := u) (x := x)
    hs).const_mul (M * Real.exp (Cbar * u))
  have heq : (fun z => M * Real.exp (Cbar * u) *
      (s * (R - s * z) / (2 * P * (u + δ)) * latTerm R P δ s u z)) =
    (fun z => (s * (R - s * z) / (2 * P * (u + δ))) * scaledLatTerm M Cbar R P δ s u z) := by
    ext z
    unfold scaledLatTerm
    ring
  rw [heq] at h
  refine h.congr_deriv ?_
  unfold scaledLatTerm
  ring

private lemma scaledLatTerm_supersol
    {R α αstar P b c M B δ s u x : ℝ}
    (hα : 0 < α) (hαstar : α ≤ αstar) (hP : αstar < P) (hM : 0 ≤ M)
    (hb : |b| ≤ B) (hτ : 0 < u + δ) (hs : s ^ 2 = 1) :
    let Cbar : ℝ := max 0 (c + B ^ 2 / (4 * (P - αstar)))
    let L := scaledLatTerm M Cbar R P δ s u x
    0 ≤ (Cbar + (R - s * x) ^ 2 / (4 * P * (u + δ) ^ 2)) * L -
      α * ((-1 / (2 * P * (u + δ)) + (R - s * x) ^ 2 / (4 * P ^ 2 * (u + δ) ^ 2)) * L) -
      b * ((s * (R - s * x) / (2 * P * (u + δ))) * L) - c * L := by
  intro Cbar L
  set τ : ℝ := u + δ
  set y : ℝ := R - s * x
  have hP_pos : 0 < P := lt_trans (lt_of_lt_of_le hα hαstar) hP
  have hP_ne : P ≠ 0 := hP_pos.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hL_nonneg : 0 ≤ L := by
    dsimp [L, scaledLatTerm, latTerm]
    exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
  set q : ℝ := s * y / (2 * P * τ)
  have hq_sq : q ^ 2 = y ^ 2 / (4 * P ^ 2 * τ ^ 2) := by
    dsimp [q]
    calc
      (s * y / (2 * P * τ)) ^ 2 = s ^ 2 * y ^ 2 / (4 * P ^ 2 * τ ^ 2) := by ring
      _ = y ^ 2 / (4 * P ^ 2 * τ ^ 2) := by rw [hs, one_mul]
  have hcoeff :
      0 ≤ (Cbar - c) + α / (2 * P * τ) + ((P - α) * q ^ 2 - b * q) := by
    have h1 : c + B ^ 2 / (4 * (P - αstar)) ≤ Cbar := le_max_right _ _
    have h2 : 0 ≤ α / (2 * P * τ) := div_nonneg hα.le (by positivity)
    have h3 := quad_complete_square_lower (q := q) hαstar hP hb
    linarith
  have hrew :
      (Cbar + y ^ 2 / (4 * P * τ ^ 2)) * L -
        α * ((-1 / (2 * P * τ) + y ^ 2 / (4 * P ^ 2 * τ ^ 2)) * L) -
        b * (q * L) - c * L =
      ((Cbar - c) + α / (2 * P * τ) + ((P - α) * q ^ 2 - b * q)) * L := by
    rw [hq_sq]
    have hterm : y ^ 2 / (4 * P * τ ^ 2) - α * (y ^ 2 / (4 * P ^ 2 * τ ^ 2)) =
        (P - α) * (y ^ 2 / (4 * P ^ 2 * τ ^ 2)) := by
      field_simp [hP_ne, hτ_ne]
    calc
      (Cbar + y ^ 2 / (4 * P * τ ^ 2)) * L -
          α * ((-1 / (2 * P * τ) + y ^ 2 / (4 * P ^ 2 * τ ^ 2)) * L) -
          b * (q * L) - c * L
        = ((Cbar - c) + α / (2 * P * τ) +
            ((y ^ 2 / (4 * P * τ ^ 2) - α * (y ^ 2 / (4 * P ^ 2 * τ ^ 2))) - b * q)) * L := by
          ring
      _ = ((Cbar - c) + α / (2 * P * τ) +
            ((P - α) * (y ^ 2 / (4 * P ^ 2 * τ ^ 2)) - b * q)) * L := by rw [hterm]
  rw [hrew]
  exact mul_nonneg hcoeff hL_nonneg

private lemma smooth_slices_hasDerivAt
    {H : ℝ → ℝ → ℝ} (hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × ℝ => H p.1 p.2))
    (u x : ℝ) :
    HasDerivAt (fun s => H s x) (deriv (fun s => H s x) u) u ∧
    HasDerivAt (fun y => H u y) (deriv (fun y => H u y) x) x ∧
    HasDerivAt (fun y => deriv (fun z => H u z) y)
      (deriv (fun y => deriv (fun z => H u z) y) x) x := by
  have h1 : DifferentiableAt ℝ (fun s => H s x) u := by
    have hcomp : ContDiff ℝ (∞ : WithTop ℕ∞) (fun s : ℝ => H s x) :=
      hH.comp (contDiff_id.prodMk contDiff_const)
    exact (hcomp.differentiable (by simp)).differentiableAt
  have h2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : ℝ => H u y) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  have h2 : DifferentiableAt ℝ (fun y => H u y) x :=
    (h2_cd.differentiable (by simp)).differentiableAt
  have h3_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun y : ℝ => deriv (fun z => H u z) y) :=
    (contDiff_succ_iff_deriv.mp (h2_cd.of_le (by simp : ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2
  have h3 : DifferentiableAt ℝ (fun y => deriv (fun z => H u z) y) x :=
    (h3_cd.differentiable (by simp)).differentiableAt
  exact ⟨h1.hasDerivAt, h2.hasDerivAt, h3.hasDerivAt⟩

/-- Proof of the 1D constant-coefficient special case of Lemma `fixed-tube-scalar-barriers`
(`paper/generic-type-i.tex`, lines 7822–7833;
`GenericTypeI.Sec09WeightedComparisonFixedTube1DStatement`). -/
theorem sec09_weighted_comparison_fixed_tube_1d :
    Sec09WeightedComparisonFixedTube1DStatement := by
  intro R h α αstar P b c A M D0 B hR hh hα hαstar hP hD0 hA hM hb
  dsimp only
  set Cbar : ℝ := max 0 (c + B ^ 2 / (4 * (P - αstar)))
  intro H hH hpde hinit hlat u₁ x₁ hu₁_pos hu₁_le hx₁_abs hDu₁
  have hP_pos : 0 < P := lt_trans (lt_of_lt_of_le hα hαstar) hP
  have hCbar_nonneg : 0 ≤ Cbar := le_max_left _ _
  set γ : ℝ := max 0 c + 1
  have hμ : 0 < γ - c := by
    have : c ≤ max 0 c := le_max_right _ _
    linarith
  have hstep : ∀ δ > 0, ∀ ε > 0,
      H u₁ x₁ ≤ gaussBarrier A Cbar D0 P u₁ x₁ +
        scaledLatTerm M Cbar R P δ 1 u₁ x₁ +
        scaledLatTerm M Cbar R P δ (-1) u₁ x₁ +
        ε * Real.exp (γ * u₁) := by
    intro δ hδ ε hε
    set W : ℝ → ℝ → ℝ := fun u x =>
      gaussBarrier A Cbar D0 P u x +
        scaledLatTerm M Cbar R P δ 1 u x +
        scaledLatTerm M Cbar R P δ (-1) u x
    set Φ : ℝ → ℝ → ℝ := fun u x => Real.exp (-γ * u) * (H u x - W u x) - ε
    set Wu : ℝ → ℝ → ℝ := fun u x =>
      (Cbar + 2 * P / (D0 - 4 * P * u) + 4 * P * x ^ 2 / (D0 - 4 * P * u) ^ 2) *
        gaussBarrier A Cbar D0 P u x +
      (Cbar + (R - 1 * x) ^ 2 / (4 * P * (u + δ) ^ 2)) * scaledLatTerm M Cbar R P δ 1 u x +
      (Cbar + (R - (-1) * x) ^ 2 / (4 * P * (u + δ) ^ 2)) * scaledLatTerm M Cbar R P δ (-1) u x
    set Wx : ℝ → ℝ → ℝ := fun u x =>
      (2 * x / (D0 - 4 * P * u)) * gaussBarrier A Cbar D0 P u x +
      (1 * (R - 1 * x) / (2 * P * (u + δ))) * scaledLatTerm M Cbar R P δ 1 u x +
      ((-1) * (R - (-1) * x) / (2 * P * (u + δ))) * scaledLatTerm M Cbar R P δ (-1) u x
    set Wxx : ℝ → ℝ → ℝ := fun u x =>
      (2 / (D0 - 4 * P * u) + 4 * x ^ 2 / (D0 - 4 * P * u) ^ 2) *
        gaussBarrier A Cbar D0 P u x +
      (-1 / (2 * P * (u + δ)) + (R - 1 * x) ^ 2 / (4 * P ^ 2 * (u + δ) ^ 2)) *
        scaledLatTerm M Cbar R P δ 1 u x +
      (-1 / (2 * P * (u + δ)) + (R - (-1) * x) ^ 2 / (4 * P ^ 2 * (u + δ) ^ 2)) *
        scaledLatTerm M Cbar R P δ (-1) u x
    set Φu : ℝ → ℝ → ℝ := fun u x =>
      Real.exp (-γ * u) * ((deriv (fun s => H s x) u - Wu u x) - γ * (H u x - W u x))
    set Φx : ℝ → ℝ → ℝ := fun u x =>
      Real.exp (-γ * u) * (deriv (fun y => H u y) x - Wx u x)
    set Φxx : ℝ → ℝ → ℝ := fun u x =>
      Real.exp (-γ * u) * (deriv (fun y => deriv (fun z => H u z) y) x - Wxx u x)
    have hDu_pos : ∀ u ∈ Set.Icc 0 u₁, 0 < D0 - 4 * P * u := fun u hu => by
      nlinarith [hu.2]
    have hτ_pos : ∀ u ∈ Set.Icc 0 u₁, 0 < u + δ := fun u hu => by linarith [hu.1]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
        (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R) := by
      have hcontH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
          (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R) := hH.continuous.continuousOn
      have hcontG : ContinuousOn (fun p : ℝ × ℝ => gaussBarrier A Cbar D0 P p.1 p.2)
          (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R) := by
        unfold gaussBarrier
        refine (((continuousOn_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_fst)).continuousOn).mul
          (continuousOn_const.div
            ((Real.continuous_sqrt.comp (continuous_const.sub
              (continuous_const.mul continuous_fst))).continuousOn)
            (fun p hp => (Real.sqrt_pos.mpr (hDu_pos p.1 hp.1)).ne'))).mul
          (Real.continuous_exp.comp_continuousOn
            ((continuous_snd.pow 2).continuousOn.div
              ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn)
              (fun p hp => (hDu_pos p.1 hp.1).ne'))))
      have hcontL : ∀ s : ℝ, ContinuousOn
          (fun p : ℝ × ℝ => scaledLatTerm M Cbar R P δ s p.1 p.2)
          (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R) := fun s => by
        unfold scaledLatTerm latTerm
        refine (continuousOn_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_fst)).continuousOn).mul ?_
        refine Real.continuous_exp.comp_continuousOn ?_
        refine (((continuous_const.sub (continuous_const.mul continuous_snd)).pow 2).neg
            ).continuousOn.div
          ((continuous_const.mul (continuous_fst.add continuous_const)).continuousOn) ?_
        intro p hp
        exact mul_ne_zero (mul_ne_zero (by norm_num) hP_pos.ne') (hτ_pos p.1 hp.1).ne'
      have hcontW : ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2)
          (Set.Icc 0 u₁ ×ˢ Set.Icc (-R) R) :=
        (hcontG.add (hcontL 1)).add (hcontL (-1))
      exact ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).continuousOn.mul
        (hcontH.sub hcontW)).sub continuousOn_const
    have hdu : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R,
        HasDerivAt (fun s => Φ s x) (Φu u x) u := by
      intro u hu x _
      have hmem : u ∈ Set.Icc 0 u₁ := ⟨hu.1.le, hu.2⟩
      have hHu := (smooth_slices_hasDerivAt hH u x).1
      have hGu := gaussBarrier_hasDerivAt_u (A := A) (Cbar := Cbar) (D0 := D0) (P := P)
        (x := x) (hDu_pos u hmem)
      have hL1u := scaledLatTerm_hasDerivAt_u (M := M) (Cbar := Cbar) (R := R) (s := 1)
        (x := x) hP_pos (hτ_pos u hmem)
      have hL2u := scaledLatTerm_hasDerivAt_u (M := M) (Cbar := Cbar) (R := R) (s := -1)
        (x := x) hP_pos (hτ_pos u hmem)
      have hWu : HasDerivAt (fun s => W s x) (Wu u x) u := (hGu.add hL1u).add hL2u
      have hexp : HasDerivAt (fun s => Real.exp (-γ * s)) (Real.exp (-γ * u) * (-γ)) u := by
        have hlin : HasDerivAt (fun s => -γ * s) (-γ) u := by
          simpa using (hasDerivAt_id u).const_mul (-γ)
        exact hlin.exp
      have hfull := (hexp.mul (hHu.sub hWu)).sub_const ε
      refine hfull.congr_deriv ?_
      dsimp [Φu]
      ring
    have hdx : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R,
        HasDerivAt (fun y => Φ u y) (Φx u x) x := by
      intro u _ x _
      have hHx := (smooth_slices_hasDerivAt hH u x).2.1
      have hGx := gaussBarrier_hasDerivAt_x (A := A) (Cbar := Cbar) (D0 := D0) (P := P)
        (u := u) (x := x)
      have hL1x := scaledLatTerm_hasDerivAt_x (M := M) (Cbar := Cbar) (R := R) (P := P)
        (δ := δ) (s := 1) (u := u) (x := x)
      have hL2x := scaledLatTerm_hasDerivAt_x (M := M) (Cbar := Cbar) (R := R) (P := P)
        (δ := δ) (s := -1) (u := u) (x := x)
      have hWx : HasDerivAt (fun y => W u y) (Wx u x) x := (hGx.add hL1x).add hL2x
      exact ((hHx.sub hWx).const_mul (Real.exp (-γ * u))).sub_const ε
    have hdxx : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R,
        HasDerivAt (fun y => Φx u y) (Φxx u x) x := by
      intro u _ x _
      have hHxx := (smooth_slices_hasDerivAt hH u x).2.2
      have hGxx := gaussBarrier_hasDerivAt_xx (A := A) (Cbar := Cbar) (D0 := D0) (P := P)
        (u := u) (x := x)
      have hL1xx := scaledLatTerm_hasDerivAt_xx (M := M) (Cbar := Cbar) (R := R) (P := P)
        (δ := δ) (s := 1) (u := u) (x := x) (by norm_num)
      have hL2xx := scaledLatTerm_hasDerivAt_xx (M := M) (Cbar := Cbar) (R := R) (P := P)
        (δ := δ) (s := -1) (u := u) (x := x) (by norm_num)
      have hWxx : HasDerivAt (fun y => Wx u y) (Wxx u x) x := (hGxx.add hL1xx).add hL2xx
      exact (hHxx.sub hWxx).const_mul (Real.exp (-γ * u))
    have hpdeΦ : ∀ u ∈ Set.Ioc 0 u₁, ∀ x ∈ Set.Ioo (-R) R,
        Φu u x - α * Φxx u x - b * Φx u x + (γ - c) * Φ u x < 0 := by
      intro u hu x hx
      have hmem : u ∈ Set.Icc 0 u₁ := ⟨hu.1.le, hu.2⟩
      have hxabs : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      have hH_le := hpde u x hu.1.le (le_trans hu.2 hu₁_le) hxabs
      have hG_ge := gaussBarrier_supersol (c := c) (u := u) (x := x) hαstar hP hA hb
        (hDu_pos u hmem)
      have hL1_ge := scaledLatTerm_supersol (R := R) (c := c) (s := 1) (u := u) (x := x)
        hα hαstar hP hM hb (hτ_pos u hmem) (by norm_num)
      have hL2_ge := scaledLatTerm_supersol (R := R) (c := c) (s := -1) (u := u) (x := x)
        hα hαstar hP hM hb (hτ_pos u hmem) (by norm_num)
      have hW_ge : 0 ≤ Wu u x - α * Wxx u x - b * Wx u x - c * W u x := by
        dsimp [W, Wu, Wx, Wxx]
        dsimp only at hG_ge hL1_ge hL2_ge
        linarith
      have hexp_pos : 0 < Real.exp (-γ * u) := Real.exp_pos _
      have hident :
          Φu u x - α * Φxx u x - b * Φx u x + (γ - c) * Φ u x =
            Real.exp (-γ * u) *
              ((deriv (fun s => H s x) u -
                  α * deriv (fun y => deriv (fun z => H u z) y) x -
                  b * deriv (fun y => H u y) x - c * H u x) -
                (Wu u x - α * Wxx u x - b * Wx u x - c * W u x)) -
              (γ - c) * ε := by
        dsimp [Φ, Φu, Φx, Φxx]
        ring
      rw [hident]
      have hterm1 :
          Real.exp (-γ * u) *
            ((deriv (fun s => H s x) u -
                α * deriv (fun y => deriv (fun z => H u z) y) x -
                b * deriv (fun y => H u y) x - c * H u x) -
              (Wu u x - α * Wxx u x - b * Wx u x - c * W u x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hexp_pos.le (by linarith)
      have hterm2 : 0 < (γ - c) * ε := mul_pos hμ hε
      linarith
    have hinitΦ : ∀ x ∈ Set.Icc (-R) R, Φ 0 x ≤ 0 := by
      intro x hx
      have hH0 := hinit x (abs_le.mpr hx)
      have hG0 : gaussBarrier A Cbar D0 P 0 x = A * Real.exp (x ^ 2 / D0) := by
        unfold gaussBarrier
        have hsqrt_ne : Real.sqrt D0 ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
        simp [div_self hsqrt_ne]
      have hL1_nn : 0 ≤ scaledLatTerm M Cbar R P δ 1 0 x := by
        unfold scaledLatTerm latTerm
        exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
      have hL2_nn : 0 ≤ scaledLatTerm M Cbar R P δ (-1) 0 x := by
        unfold scaledLatTerm latTerm
        exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
      dsimp [Φ, W]
      rw [hG0]
      simp only [mul_zero, Real.exp_zero, one_mul]
      linarith
    have hlatΦ : ∀ u ∈ Set.Icc 0 u₁, Φ u (-R) ≤ 0 ∧ Φ u R ≤ 0 := by
      intro u hu
      have hbd := hlat u hu.1 (le_trans hu.2 hu₁_le)
      have hexpC : 1 ≤ Real.exp (Cbar * u) := Real.one_le_exp (mul_nonneg hCbar_nonneg hu.1)
      have hG_nn : ∀ x : ℝ, 0 ≤ gaussBarrier A Cbar D0 P u x := fun x => by
        unfold gaussBarrier
        exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
          (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
      have hL_nn : ∀ s x : ℝ, 0 ≤ scaledLatTerm M Cbar R P δ s u x := fun s x => by
        unfold scaledLatTerm latTerm
        exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
      have hM_le_L2 : M ≤ scaledLatTerm M Cbar R P δ (-1) u (-R) := by
        unfold scaledLatTerm latTerm
        have hzero : R - -1 * -R = 0 := by ring
        rw [hzero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
          Real.exp_zero, mul_one]
        nlinarith
      have hM_le_L1 : M ≤ scaledLatTerm M Cbar R P δ 1 u R := by
        unfold scaledLatTerm latTerm
        have hzero : R - 1 * R = 0 := by ring
        rw [hzero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
          Real.exp_zero, mul_one]
        nlinarith
      have hexp_pos : 0 < Real.exp (-γ * u) := Real.exp_pos _
      constructor
      · dsimp [Φ, W]
        have hdiff : H u (-R) -
            (gaussBarrier A Cbar D0 P u (-R) + scaledLatTerm M Cbar R P δ 1 u (-R) +
              scaledLatTerm M Cbar R P δ (-1) u (-R)) ≤ 0 := by
          linarith [hbd.1, hG_nn (-R), hL_nn 1 (-R), hM_le_L2]
        nlinarith
      · dsimp [Φ, W]
        have hdiff : H u R -
            (gaussBarrier A Cbar D0 P u R + scaledLatTerm M Cbar R P δ 1 u R +
              scaledLatTerm M Cbar R P δ (-1) u R) ≤ 0 := by
          linarith [hbd.2, hG_nn R, hL_nn (-1) R, hM_le_L1]
        nlinarith
    have hmax := parabolic_max_principle_1d hR hu₁_pos hα hμ hcont hdu hdx hdxx hpdeΦ hinitΦ hlatΦ
      u₁ ⟨hu₁_pos.le, le_rfl⟩ x₁ (abs_le.mp hx₁_abs)
    have hmul : H u₁ x₁ - W u₁ x₁ ≤ ε * Real.exp (γ * u₁) := by
      dsimp [Φ] at hmax
      have h1 : Real.exp (-γ * u₁) * (H u₁ x₁ - W u₁ x₁) ≤ ε := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (γ * u₁)).le
      have hcancel : Real.exp (γ * u₁) * (Real.exp (-γ * u₁) * (H u₁ x₁ - W u₁ x₁)) =
          H u₁ x₁ - W u₁ x₁ := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rw [hcancel] at h2
      linarith
    dsimp [W] at hmul
    linarith
  have hstep_δ : ∀ δ > 0,
      H u₁ x₁ ≤ gaussBarrier A Cbar D0 P u₁ x₁ +
        scaledLatTerm M Cbar R P δ 1 u₁ x₁ +
        scaledLatTerm M Cbar R P δ (-1) u₁ x₁ := by
    intro δ hδ
    by_contra hgt
    push Not at hgt
    set gap : ℝ := H u₁ x₁ - (gaussBarrier A Cbar D0 P u₁ x₁ +
      scaledLatTerm M Cbar R P δ 1 u₁ x₁ + scaledLatTerm M Cbar R P δ (-1) u₁ x₁)
    have hgap : 0 < gap := sub_pos.mpr hgt
    set ε : ℝ := gap / (2 * Real.exp (γ * u₁))
    have hε : 0 < ε := div_pos hgap (mul_pos two_pos (Real.exp_pos _))
    have hbound := hstep δ hδ ε hε
    have heq : ε * Real.exp (γ * u₁) = gap / 2 := by
      dsimp [ε]
      field_simp [(Real.exp_pos (γ * u₁)).ne']
    linarith
  have htendL : ∀ s : ℝ, Tendsto (fun δ => scaledLatTerm M Cbar R P δ s u₁ x₁)
      (𝓝[>] (0 : ℝ)) (𝓝 (scaledLatTerm M Cbar R P 0 s u₁ x₁)) := by
    intro s
    have hcont_at : ContinuousAt (fun δ => scaledLatTerm M Cbar R P δ s u₁ x₁) 0 := by
      unfold scaledLatTerm latTerm
      refine continuousAt_const.mul ?_
      refine Real.continuous_exp.continuousAt.comp ?_
      refine continuousAt_const.div ?_ ?_
      · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
      · simp only [add_zero]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hP_pos.ne') hu₁_pos.ne'
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto
      (fun δ => gaussBarrier A Cbar D0 P u₁ x₁ +
        scaledLatTerm M Cbar R P δ 1 u₁ x₁ +
        scaledLatTerm M Cbar R P δ (-1) u₁ x₁)
      (𝓝[>] (0 : ℝ))
      (𝓝 (gaussBarrier A Cbar D0 P u₁ x₁ +
        scaledLatTerm M Cbar R P 0 1 u₁ x₁ +
        scaledLatTerm M Cbar R P 0 (-1) u₁ x₁)) :=
    (tendsto_const_nhds.add (htendL 1)).add (htendL (-1))
  have hlim : H u₁ x₁ ≤ gaussBarrier A Cbar D0 P u₁ x₁ +
      scaledLatTerm M Cbar R P 0 1 u₁ x₁ +
      scaledLatTerm M Cbar R P 0 (-1) u₁ x₁ :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ => hstep_δ δ hδ)
  rw [gaussBarrier_eq_sqrt_div hD0] at hlim
  unfold scaledLatTerm latTerm at hlim
  have hsub1 : R - 1 * x₁ = R - x₁ := by ring
  have hsub2 : R - -1 * x₁ = R + x₁ := by ring
  rw [hsub1, hsub2, add_zero] at hlim
  linarith

/-! ### Concrete product heat operator check & full product-tube comparison -/

section ProductTube

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff

/-- The round product metric `g_{S²(1)} + dx²` on `Cyl = S² × ℝ`. -/
noncomputable def sec09ProductCylMetric : SmoothRiemannianMetric CylModel Cyl :=
  cylinderMetric (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

/-- The concrete product heat operator `(∂_u - Δ_{g_{S²} + dx²}) F(u, p)` on `ℝ × Cyl`. -/
noncomputable def sec09ProductHeatOperator (F : ℝ → Cyl → ℝ) (u : ℝ) (p : Cyl) : ℝ :=
  deriv (fun s : ℝ => F s p) u -
    Operator.laplacian (leviCivitaConnection sec09ProductCylMetric) sec09ProductCylMetric (F u) p

private def staticProductCylFamily : MetricConnectionFamily (I := CylModel) (M := Cyl) ℝ where
  metric := fun _ => sec09ProductCylMetric
  connection := fun _ => leviCivitaConnection sec09ProductCylMetric
  metricCompatible := fun _ => leviCivitaConnection_isMetricCompatible sec09ProductCylMetric

private lemma deriv_nonneg_of_isMaxOn_Icc_wt {f : ℝ → ℝ} {a b t₀ : ℝ}
    (ha : a < t₀) (hb : t₀ ≤ b) (hmax : IsMaxOn f (Set.Icc a b) t₀)
    (hdiff : DifferentiableAt ℝ f t₀) :
    0 ≤ deriv f t₀ := by
  by_contra hlt
  push Not at hlt
  have hslope := hdiff.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ • (f (t₀ + h) - f t₀) < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (r / 2) ((t₀ - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ha))
  have hmem : t₀ + (-δ) ∈ Set.Icc a b := by
    have hδ_le : δ ≤ (t₀ - a) / 2 := min_le_right _ _
    constructor <;> linarith
  have hdist : dist (-δ) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ r / 2 := min_le_left _ _
    linarith
  have hneg := hr hdist (neg_lt_zero.mpr hδ_pos)
  simp only [smul_eq_mul, inv_neg] at hneg
  have hle : f (t₀ + (-δ)) ≤ f t₀ := hmax hmem
  have hnn : 0 ≤ -(δ⁻¹) * (f (t₀ + (-δ)) - f t₀) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [inv_pos.mpr hδ_pos]) (sub_nonpos.mpr hle)
  linarith

private lemma slice_contMDiff_of_openTime {I : Set ℝ} {F : ℝ → Cyl → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ))
    {u : ℝ} (hu : u ∈ I) :
    ContMDiff CylModel 𝓘(ℝ, ℝ) ∞ (F u) := by
  have hcomp : ContMDiffOn CylModel 𝓘(ℝ, ℝ) ∞ (F u) Set.univ :=
    hF.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨hu, trivial⟩)
  exact contMDiffOn_univ.mp hcomp

private lemma time_differentiableAt_of_openTime {I : Set ℝ} {F : ℝ → Cyl → ℝ}
    (hI : IsOpen I)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ))
    {u : ℝ} (hu : u ∈ I) (p : Cyl) :
    DifferentiableAt ℝ (fun s : ℝ => F s p) u := by
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => F s p) I :=
    hF.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hs => ⟨hs, trivial⟩)
  have hat : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => F s p) u :=
    (hcomp u hu).contMDiffAt (hI.mem_nhds hu)
  exact (contMDiffAt_iff_contDiffAt.mp hat).differentiableAt (by simp)

/-- Concrete regression witness: the product heat operator `∂_u - Δ_{g_{S²} + dx²}` on
`ℝ × (S² × ℝ)` satisfies ALL FOUR operator hypotheses of the repaired
`Sec09WeightedComparisonFixedTubeStatement` with `α = 1`, `b = 0`, `c = 0`. -/
theorem sec09ProductHeatOperator_satisfies_interface
    (R h αstar P B C0 : ℝ)
    (hR : 0 < R) (hh : 0 < h) (h1α : 1 ≤ αstar) (hαP : αstar < P)
    (hB : 0 ≤ B) (hC0 : 0 ≤ C0) :
    (∀ (u : ℝ) (p : Cyl), 0 ≤ u → u ≤ h → |p.2| ≤ R →
      0 < (1 : ℝ) ∧ (1 : ℝ) ≤ αstar ∧ |(0 : ℝ)| ≤ B ∧ (0 : ℝ) ≤ C0) ∧
    (∀ (I : Set ℝ) (F G : ℝ → Cyl → ℝ),
      IsOpen I →
      ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => G q.1 q.2) (I ×ˢ Set.univ) →
      ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
        sec09ProductHeatOperator (fun s q => F s q - G s q) u p =
          sec09ProductHeatOperator F u p - sec09ProductHeatOperator G u p) ∧
    (∀ (I : Set ℝ) (γ : ℝ) (F : ℝ → Cyl → ℝ),
      IsOpen I →
      ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
      ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
        sec09ProductHeatOperator (fun s q => Real.exp (-γ * s) * F s q) u p =
          Real.exp (-γ * u) * (sec09ProductHeatOperator F u p - γ * F u p)) ∧
    (∀ (I : Set ℝ) (F : ℝ → Cyl → ℝ) (u₁ u₀ : ℝ) (p₀ : Cyl),
      IsOpen I → Set.Icc 0 u₁ ⊆ I → u₁ ≤ h →
      ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => F q.1 q.2) (I ×ˢ Set.univ) →
      0 < u₀ → u₀ ≤ u₁ → |p₀.2| < R →
      IsMaxOn (fun q : ℝ × Cyl => F q.1 q.2)
        (Set.Icc 0 u₁ ×ˢ {p : Cyl | |p.2| ≤ R}) (u₀, p₀) →
      0 ≤ sec09ProductHeatOperator F u₀ p₀ + (0 : ℝ) * F u₀ p₀) ∧
    (∀ (I : Set ℝ) (φ : ℝ → ℝ → ℝ),
      IsOpen I →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => φ q.1 q.2) (I ×ˢ Set.univ) →
      ∀ u p, u ∈ I → 0 ≤ u → u ≤ h → |p.2| ≤ R →
        sec09ProductHeatOperator (fun s q => φ s q.2) u p =
          deriv (fun s : ℝ => φ s p.2) u -
            (1 : ℝ) * deriv (fun y : ℝ => deriv (fun z : ℝ => φ u z) y) p.2 -
            (0 : ℝ) * deriv (fun y : ℝ => φ u y) p.2 -
            (0 : ℝ) * φ u p.2) := by
  have _ := hR; have _ := hh; have _ := hαP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _
    exact ⟨zero_lt_one, h1α, by simpa using hB, hC0⟩
  · intro I F G hI hF hG u p hu _ _ _
    unfold sec09ProductHeatOperator
    have hFt := time_differentiableAt_of_openTime hI hF hu p
    have hGt := time_differentiableAt_of_openTime hI hG hu p
    have hFx := slice_contMDiff_of_openTime hF hu
    have hGx := slice_contMDiff_of_openTime hG hu
    have hd : deriv (fun s : ℝ => F s p - G s p) u =
        deriv (fun s : ℝ => F s p) u - deriv (fun s : ℝ => G s p) u :=
      deriv_sub hFt hGt
    have hlap : laplacianAt (I := CylModel) staticProductCylFamily u (F u - G u) p =
        laplacianAt (I := CylModel) staticProductCylFamily u (F u) p -
          laplacianAt (I := CylModel) staticProductCylFamily u (G u) p :=
      laplacianAt_sub (I := CylModel) staticProductCylFamily u
        (hFx.mdifferentiable (by simp)) (hGx.mdifferentiable (by simp))
        (Operator.gradientFun_mdiffAt (I := CylModel) sec09ProductCylMetric hFx p)
        (Operator.gradientFun_mdiffAt (I := CylModel) sec09ProductCylMetric hGx p)
    change deriv (fun s : ℝ => F s p - G s p) u -
        laplacianAt (I := CylModel) staticProductCylFamily u (F u - G u) p = _
    rw [hd, hlap]
    dsimp [laplacianAt, staticProductCylFamily]
    ring
  · intro I γ F hI hF u p hu _ _ _
    unfold sec09ProductHeatOperator
    have hFt := time_differentiableAt_of_openTime hI hF hu p
    have hFx := slice_contMDiff_of_openTime hF hu
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (-γ * Real.exp (-γ * u)) u := by
      have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) u := by
        simpa using (hasDerivAt_id u).const_mul (-γ)
      simpa [mul_comm] using hlin.exp
    have hmul_d : HasDerivAt (fun s : ℝ => Real.exp (-γ * s) * F s p)
        (-γ * Real.exp (-γ * u) * F u p + Real.exp (-γ * u) * deriv (fun s => F s p) u) u :=
      hexp_d.mul hFt.hasDerivAt
    have hsm : (fun q : Cyl => Real.exp (-γ * u) * F u q) = Real.exp (-γ * u) • F u := rfl
    have hlap : laplacianAt (I := CylModel) staticProductCylFamily u
        (Real.exp (-γ * u) • F u) p =
        Real.exp (-γ * u) * laplacianAt (I := CylModel) staticProductCylFamily u (F u) p :=
      laplacianAt_smul (I := CylModel) staticProductCylFamily u (Real.exp (-γ * u))
        (hFx.mdifferentiable (by simp))
        (Operator.gradientFun_mdiffAt (I := CylModel) sec09ProductCylMetric hFx p)
    rw [hmul_d.deriv]
    change _ - laplacianAt (I := CylModel) staticProductCylFamily u
        (Real.exp (-γ * u) • F u) p = _
    rw [hlap]
    dsimp [laplacianAt, staticProductCylFamily]
    ring
  · intro I F u₁ u₀ p₀ hI hIsub _ hF hu₀_pos hu₀_le hp₀_lt hmax
    rw [zero_mul, add_zero]
    have hu₀_mem : u₀ ∈ I := hIsub ⟨hu₀_pos.le, hu₀_le⟩
    have hFt := time_differentiableAt_of_openTime hI hF hu₀_mem p₀
    have hFx := slice_contMDiff_of_openTime hF hu₀_mem
    have htime_max : IsMaxOn (fun s : ℝ => F s p₀) (Set.Icc 0 u₁) u₀ := fun s hs =>
      hmax (show (s, p₀) ∈ Set.Icc 0 u₁ ×ˢ {p : Cyl | |p.2| ≤ R} from ⟨hs, hp₀_lt.le⟩)
    have hdu_nn : 0 ≤ deriv (fun s : ℝ => F s p₀) u₀ :=
      deriv_nonneg_of_isMaxOn_Icc_wt hu₀_pos hu₀_le htime_max hFt
    have hspace_max : IsLocalMax (F u₀) p₀ := by
      have hopen : IsOpen {p : Cyl | |p.2| < R} :=
        isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds hp₀_lt] with q hq
      exact hmax (show (u₀, q) ∈ Set.Icc 0 u₁ ×ˢ {p : Cyl | |p.2| ≤ R} from
        ⟨⟨hu₀_pos.le, hu₀_le⟩, hq.le⟩)
    have hlap_np : laplacianAt (I := CylModel) staticProductCylFamily u₀ (F u₀) p₀ ≤ 0 :=
      laplacianAt_nonpos_at_spatial_max (I := CylModel) staticProductCylFamily u₀ hspace_max hFx
    unfold sec09ProductHeatOperator
    dsimp [laplacianAt, staticProductCylFamily] at hlap_np
    linarith
  · intro I φ hI hφ u p hu _ _ _
    unfold sec09ProductHeatOperator
    have hφx : ContDiff ℝ ∞ (fun y : ℝ => φ u y) := by
      have hcomp : ContDiffOn ℝ ∞ (fun y : ℝ => φ u y) Set.univ :=
        hφ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ _ => ⟨hu, trivial⟩)
      exact contDiffOn_univ.mp hcomp
    have hlap := Operator.laplacian_comp_height_cylinderMetric
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) hφx p
    change deriv (fun s : ℝ => φ s p.2) u -
        Operator.laplacian (leviCivitaConnection sec09ProductCylMetric) sec09ProductCylMetric
          (fun q : Cyl => φ u q.2) p = _
    rw [sec09ProductCylMetric, hlap]
    ring

private lemma gaussBarrier_contDiffOn (A Cbar D0 P : ℝ) (hP : 0 < P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => gaussBarrier A Cbar D0 P q.1 q.2)
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) := by
  have hden_pos : ∀ q ∈ Set.Iio (D0 / (4 * P)) ×ˢ (Set.univ : Set ℝ), 0 < D0 - 4 * P * q.1 := by
    intro q hq
    have hlt : q.1 < D0 / (4 * P) := hq.1
    have hmul : 4 * P * q.1 < D0 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * P)).mp hlt
      linarith
    linarith
  have hden_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => D0 - 4 * P * q.1)
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_fst)
  have hsqrt_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (D0 - 4 * P * q.1))
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) :=
    hden_cd.sqrt fun q hq => (hden_pos q hq).ne'
  have hratio_cd : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => Real.sqrt D0 / Real.sqrt (D0 - 4 * P * q.1))
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) :=
    contDiffOn_const.div hsqrt_cd fun q hq => (Real.sqrt_pos.mpr (hden_pos q hq)).ne'
  have hexp1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => A * Real.exp (Cbar * q.1))
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_fst).exp)
  have hexp2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Real.exp (q.2 ^ 2 / (D0 - 4 * P * q.1)))
      (Set.Iio (D0 / (4 * P)) ×ˢ Set.univ) :=
    ((contDiffOn_snd.pow 2).div hden_cd fun q hq => (hden_pos q hq).ne').exp
  unfold gaussBarrier
  exact (hexp1.mul hratio_cd).mul hexp2

private lemma scaledLatTerm_contDiffOn (M Cbar R P δ s : ℝ) (hP : 0 < P) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => scaledLatTerm M Cbar R P δ s q.1 q.2)
      (Set.Ioi (-δ) ×ˢ Set.univ) := by
  have hden_pos : ∀ q ∈ Set.Ioi (-δ) ×ˢ (Set.univ : Set ℝ), 0 < 4 * P * (q.1 + δ) := by
    intro q hq
    have hgt : -δ < q.1 := hq.1
    have : 0 < q.1 + δ := by linarith
    positivity
  have hden_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => 4 * P * (q.1 + δ))
      (Set.Ioi (-δ) ×ˢ Set.univ) :=
    contDiffOn_const.mul (contDiffOn_fst.add contDiffOn_const)
  have hnum_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => -((R - s * q.2) ^ 2))
      (Set.Ioi (-δ) ×ˢ Set.univ) :=
    ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_snd)).pow 2).neg
  have hexp1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => M * Real.exp (Cbar * q.1))
      (Set.Ioi (-δ) ×ˢ Set.univ) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_fst).exp)
  have hexp2 : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => Real.exp (-((R - s * q.2) ^ 2) / (4 * P * (q.1 + δ))))
      (Set.Ioi (-δ) ×ˢ Set.univ) :=
    (hnum_cd.div hden_cd fun q hq => (hden_pos q hq).ne').exp
  unfold scaledLatTerm latTerm
  exact hexp1.mul hexp2

/-- Unconditional full proof of `Sec09WeightedComparisonFixedTubeStatement`
(`paper/generic-type-i.tex`, lines 7822--7833, Lemma `fixed-tube-scalar-barriers`) on the
product tube `[0, h] × S² × [-R, R]` for any variable-coefficient parabolic operator `L_op`
satisfying the repaired smooth-function interface. -/
theorem sec09_weighted_comparison_fixed_tube : Sec09WeightedComparisonFixedTubeStatement := by
  intro R h αstar P B C0 A M D0 hR hh hαstar hαP hB hD0 hA hM
  dsimp only
  set Cbar : ℝ := max 0 (C0 + B ^ 2 / (4 * (P - αstar)))
  intro α b c L_op hcoeff hsub hdamp hmax_princ haxial H hH hpdeH hinit hlat
    u₁ p₁ hu₁_pos hu₁_le hp₁_abs hDu₁
  have hP_pos : 0 < P := lt_trans hαstar hαP
  have hCbar_nonneg : 0 ≤ Cbar := le_max_left _ _
  set γ : ℝ := max 0 C0 + 1
  have hγ_gt : ∀ u p, 0 ≤ u → u ≤ h → |p.2| ≤ R → 0 < γ - c u p := by
    intro u p hu0 huh hpR
    have hc : c u p ≤ C0 := (hcoeff u p hu0 huh hpR).2.2.2
    have hC0m : C0 ≤ max 0 C0 := le_max_right _ _
    linarith
  have hstep : ∀ δ > 0, ∀ ε > 0,
      H u₁ p₁ ≤ gaussBarrier A Cbar D0 P u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ 1 u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ (-1) u₁ p₁.2 +
        ε * Real.exp (γ * u₁) := by
    intro δ hδ ε hε
    let I : Set ℝ := Set.Ioo (-δ) (D0 / (4 * P))
    have hI_open : IsOpen I := isOpen_Ioo
    have hI_sub : Set.Icc 0 u₁ ⊆ I := by
      intro u hu
      refine ⟨by linarith [hu.1], ?_⟩
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * P)]
      have : 4 * P * u ≤ 4 * P * u₁ := mul_le_mul_of_nonneg_left hu.2 (by positivity)
      linarith
    let W : ℝ → ℝ → ℝ := fun u x =>
      gaussBarrier A Cbar D0 P u x +
        scaledLatTerm M Cbar R P δ 1 u x +
        scaledLatTerm M Cbar R P δ (-1) u x
    have hW_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2) (I ×ˢ Set.univ) := by
      have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => gaussBarrier A Cbar D0 P q.1 q.2)
          (I ×ˢ Set.univ) :=
        (gaussBarrier_contDiffOn A Cbar D0 P hP_pos).mono
          (Set.prod_mono Set.Ioo_subset_Iio_self Subset.rfl)
      have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => scaledLatTerm M Cbar R P δ 1 q.1 q.2)
          (I ×ˢ Set.univ) :=
        (scaledLatTerm_contDiffOn M Cbar R P δ 1 hP_pos).mono
          (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)
      have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => scaledLatTerm M Cbar R P δ (-1) q.1 q.2)
          (I ×ˢ Set.univ) :=
        (scaledLatTerm_contDiffOn M Cbar R P δ (-1) hP_pos).mono
          (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)
      exact (h1.add h2).add h3
    have hW_cyl : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => W q.1 q.2.2) (I ×ˢ Set.univ) := by
      have hproj : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun q : ℝ × Cyl => (q.1, q.2.2)) (I ×ˢ Set.univ) :=
        (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
      exact (contMDiffOn_iff_contDiffOn.mpr hW_cd).comp hproj
        (fun _ (hq : _ ∈ I ×ˢ Set.univ) => ⟨hq.1, trivial⟩)
    have hH_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => H q.1 q.2) (I ×ˢ Set.univ) := hH.contMDiffOn
    let D : ℝ → Cyl → ℝ := fun u p => H u p - W u p.2
    have hD_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => D q.1 q.2) (I ×ˢ Set.univ) := hH_on.sub hW_cyl
    let E : ℝ → Cyl → ℝ := fun u p => Real.exp (-γ * u) * D u p
    have hexp_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => Real.exp (-γ * q.1)) (I ×ˢ Set.univ) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
        contMDiff_fst).contMDiffOn
    have hE_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => E q.1 q.2) (I ×ˢ Set.univ) := hexp_on.mul hD_on
    let Φ : ℝ → Cyl → ℝ := fun u p => E u p - ε
    have hΦ_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Cyl => Φ q.1 q.2) (I ×ˢ Set.univ) := hE_on.sub contMDiffOn_const
    let K : Set (ℝ × Cyl) := Set.Icc 0 u₁ ×ˢ {p : Cyl | |p.2| ≤ R}
    have hK_cpt : IsCompact K := by
      have htub : {p : Cyl | |p.2| ≤ R} = Set.univ ×ˢ Set.Icc (-R) R := by
        ext p
        simp [abs_le]
      rw [show K = Set.Icc 0 u₁ ×ˢ (Set.univ ×ˢ Set.Icc (-R) R) by rw [← htub]]
      exact isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
    have hK_ne : K.Nonempty := ⟨(u₁, p₁), ⟨hu₁_pos.le, le_rfl⟩, hp₁_abs⟩
    have hΦ_cont : ContinuousOn (fun q : ℝ × Cyl => Φ q.1 q.2) K :=
      (hΦ_on.mono (Set.prod_mono hI_sub (Set.subset_univ _))).continuousOn
    obtain ⟨⟨u₀, p₀⟩, hmem₀, hmax₀⟩ := hK_cpt.exists_isMaxOn hK_ne hΦ_cont
    have hΦ_nonpos : Φ u₀ p₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hu₀_pos : 0 < u₀ := by
        by_contra hle0
        have hu0 : u₀ = 0 := le_antisymm (not_lt.mp hle0) hmem₀.1.1
        have hH0 := hinit p₀ hmem₀.2
        have hG0 : gaussBarrier A Cbar D0 P 0 p₀.2 = A * Real.exp (p₀.2 ^ 2 / D0) := by
          unfold gaussBarrier
          have hsqrt_ne : Real.sqrt D0 ≠ 0 := (Real.sqrt_pos.mpr hD0).ne'
          simp [div_self hsqrt_ne]
        have hL1_nn : 0 ≤ scaledLatTerm M Cbar R P δ 1 0 p₀.2 := by
          unfold scaledLatTerm latTerm
          exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
        have hL2_nn : 0 ≤ scaledLatTerm M Cbar R P δ (-1) 0 p₀.2 := by
          unfold scaledLatTerm latTerm
          exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
        have hle : Φ u₀ p₀ ≤ -ε := by
          rw [hu0]
          dsimp [Φ, E, D, W]
          rw [hG0]
          simp only [mul_zero, Real.exp_zero, one_mul]
          linarith
        linarith
      have hp₀_lt : |p₀.2| < R := by
        by_contra hge
        have heqR : |p₀.2| = R := le_antisymm hmem₀.2 (not_lt.mp hge)
        have hbd := hlat u₀ p₀ hmem₀.1.1 (le_trans hmem₀.1.2 hu₁_le) heqR
        have hexpC : 1 ≤ Real.exp (Cbar * u₀) := Real.one_le_exp (mul_nonneg hCbar_nonneg hmem₀.1.1)
        have hG_nn : 0 ≤ gaussBarrier A Cbar D0 P u₀ p₀.2 := by
          unfold gaussBarrier
          exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
        have hL1_nn : 0 ≤ scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 := by
          unfold scaledLatTerm latTerm
          exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
        have hL2_nn : 0 ≤ scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 := by
          unfold scaledLatTerm latTerm
          exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
        have hM_le_W : M ≤ W u₀ p₀.2 := by
          rcases abs_eq hR.le |>.mp heqR with hR1 | hR2
          · have hM1 : M ≤ scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 := by
              unfold scaledLatTerm latTerm
              rw [hR1, one_mul, sub_self]
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
                zero_div, Real.exp_zero, mul_one]
              nlinarith
            dsimp [W]; linarith
          · have hM2 : M ≤ scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 := by
              unfold scaledLatTerm latTerm
              have hzero : R - -1 * p₀.2 = 0 := by linarith
              rw [hzero]
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
                zero_div, Real.exp_zero, mul_one]
              nlinarith
            dsimp [W]; linarith
        have hD_np : D u₀ p₀ ≤ 0 := by dsimp [D]; linarith
        have hE_np : E u₀ p₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hD_np
        have : Φ u₀ p₀ ≤ -ε := by dsimp [Φ]; linarith
        linarith
      have hmax_ineq : 0 ≤ L_op Φ u₀ p₀ + c u₀ p₀ * Φ u₀ p₀ :=
        hmax_princ I Φ u₁ u₀ p₀ hI_open hI_sub hu₁_le hΦ_on hu₀_pos hmem₀.1.2 hp₀_lt hmax₀
      have hu₀_I : u₀ ∈ I := hI_sub hmem₀.1
      have hu₀_h : u₀ ≤ h := le_trans hmem₀.1.2 hu₁_le
      have hconst_on : ContMDiffOn (𝓘(ℝ, ℝ).prod CylModel) 𝓘(ℝ, ℝ) ∞
          (fun _ : ℝ × Cyl => ε) (I ×ˢ Set.univ) := contMDiffOn_const
      have hL_const : L_op (fun _ _ => ε) u₀ p₀ = -c u₀ p₀ * ε := by
        have hax := haxial I (fun _ _ => ε) hI_open contDiffOn_const u₀ p₀ hu₀_I
          hmem₀.1.1 hu₀_h hmem₀.2
        simpa [deriv_const] using hax
      have hL_Φ : L_op Φ u₀ p₀ =
          Real.exp (-γ * u₀) * (L_op D u₀ p₀ - γ * D u₀ p₀) + c u₀ p₀ * ε := by
        have h1 := hsub I E (fun _ _ => ε) hI_open hE_on hconst_on u₀ p₀ hu₀_I
          hmem₀.1.1 hu₀_h hmem₀.2
        have h2 := hdamp I γ D hI_open hD_on u₀ p₀ hu₀_I hmem₀.1.1 hu₀_h hmem₀.2
        change L_op (fun s q => E s q - ε) u₀ p₀ = _
        rw [h1, h2, hL_const]
        ring
      have hL_D : L_op D u₀ p₀ = L_op H u₀ p₀ - L_op (fun s q => W s q.2) u₀ p₀ :=
        hsub I H (fun s q => W s q.2) hI_open hH_on hW_cyl u₀ p₀ hu₀_I hmem₀.1.1 hu₀_h hmem₀.2
      have hL_W_nn : 0 ≤ L_op (fun s q => W s q.2) u₀ p₀ := by
        rw [haxial I W hI_open hW_cd u₀ p₀ hu₀_I hmem₀.1.1 hu₀_h hmem₀.2]
        have hDu₀ : 0 < D0 - 4 * P * u₀ := by
          have : 4 * P * u₀ ≤ 4 * P * u₁ := mul_le_mul_of_nonneg_left hmem₀.1.2 (by positivity)
          linarith
        have hτ₀ : 0 < u₀ + δ := by linarith
        obtain ⟨hα0, hαle, hble, hcle⟩ := hcoeff u₀ p₀ hmem₀.1.1 hu₀_h hmem₀.2
        have hg_d := gaussBarrier_hasDerivAt_u
          (A := A) (Cbar := Cbar) (D0 := D0) (P := P) (u := u₀) (x := p₀.2) hDu₀
        have hg_xx := gaussBarrier_hasDerivAt_xx
          (A := A) (Cbar := Cbar) (D0 := D0) (P := P) (u := u₀) (x := p₀.2)
        have hl1_d := scaledLatTerm_hasDerivAt_u
          (M := M) (Cbar := Cbar) (R := R) (P := P) (δ := δ) (s := 1) (u := u₀) (x := p₀.2)
          hP_pos hτ₀
        have hl1_xx := scaledLatTerm_hasDerivAt_xx
          (M := M) (Cbar := Cbar) (R := R) (P := P) (δ := δ) (s := 1) (u := u₀) (x := p₀.2)
          (by norm_num)
        have hl2_d := scaledLatTerm_hasDerivAt_u
          (M := M) (Cbar := Cbar) (R := R) (P := P) (δ := δ) (s := -1) (u := u₀) (x := p₀.2)
          hP_pos hτ₀
        have hl2_xx := scaledLatTerm_hasDerivAt_xx
          (M := M) (Cbar := Cbar) (R := R) (P := P) (δ := δ) (s := -1) (u := u₀) (x := p₀.2)
          (by norm_num)
        have hWu : deriv (fun s => W s p₀.2) u₀ =
            (Cbar + 2 * P / (D0 - 4 * P * u₀) + 4 * P * p₀.2 ^ 2 / (D0 - 4 * P * u₀) ^ 2) *
              gaussBarrier A Cbar D0 P u₀ p₀.2 +
            (Cbar + (R - 1 * p₀.2) ^ 2 / (4 * P * (u₀ + δ) ^ 2)) *
              scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 +
            (Cbar + (R - (-1) * p₀.2) ^ 2 / (4 * P * (u₀ + δ) ^ 2)) *
              scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 :=
          ((hg_d.add hl1_d).add hl2_d).deriv
        have hWx_fn : ∀ y : ℝ, deriv (fun z => W u₀ z) y =
            (2 * y / (D0 - 4 * P * u₀)) * gaussBarrier A Cbar D0 P u₀ y +
            (1 * (R - 1 * y) / (2 * P * (u₀ + δ))) * scaledLatTerm M Cbar R P δ 1 u₀ y +
            ((-1) * (R - (-1) * y) / (2 * P * (u₀ + δ))) *
              scaledLatTerm M Cbar R P δ (-1) u₀ y := fun y =>
          (((gaussBarrier_hasDerivAt_x (A := A) (Cbar := Cbar) (D0 := D0) (P := P)
              (u := u₀) (x := y)).add
            (scaledLatTerm_hasDerivAt_x (M := M) (Cbar := Cbar) (R := R) (P := P)
              (δ := δ) (s := 1) (u := u₀) (x := y))).add
            (scaledLatTerm_hasDerivAt_x (M := M) (Cbar := Cbar) (R := R) (P := P)
              (δ := δ) (s := -1) (u := u₀) (x := y))).deriv
        have hWx : deriv (fun y => W u₀ y) p₀.2 =
            (2 * p₀.2 / (D0 - 4 * P * u₀)) * gaussBarrier A Cbar D0 P u₀ p₀.2 +
            (1 * (R - 1 * p₀.2) / (2 * P * (u₀ + δ))) * scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 +
            ((-1) * (R - (-1) * p₀.2) / (2 * P * (u₀ + δ))) *
              scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 := hWx_fn p₀.2
        have hWxx : deriv (fun y => deriv (fun z => W u₀ z) y) p₀.2 =
            (2 / (D0 - 4 * P * u₀) + 4 * p₀.2 ^ 2 / (D0 - 4 * P * u₀) ^ 2) *
              gaussBarrier A Cbar D0 P u₀ p₀.2 +
            (-1 / (2 * P * (u₀ + δ)) + (R - 1 * p₀.2) ^ 2 / (4 * P ^ 2 * (u₀ + δ) ^ 2)) *
              scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 +
            (-1 / (2 * P * (u₀ + δ)) + (R - (-1) * p₀.2) ^ 2 / (4 * P ^ 2 * (u₀ + δ) ^ 2)) *
              scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 := by
          simp_rw [hWx_fn]
          exact ((hg_xx.add hl1_xx).add hl2_xx).deriv
        rw [hWu, hWx, hWxx]
        have hG_pde := gaussBarrier_supersol
          (α := α u₀ p₀) (αstar := αstar) (P := P) (b := b u₀ p₀) (c := C0)
          (A := A) (D0 := D0) (B := B) (u := u₀) (x := p₀.2) hαle hαP hA hble hDu₀
        have hL1_pde := scaledLatTerm_supersol
          (R := R) (α := α u₀ p₀) (αstar := αstar) (P := P) (b := b u₀ p₀) (c := C0)
          (M := M) (B := B) (δ := δ) (s := 1) (u := u₀) (x := p₀.2)
          hα0 hαle hαP hM hble hτ₀ (by norm_num)
        have hL2_pde := scaledLatTerm_supersol
          (R := R) (α := α u₀ p₀) (αstar := αstar) (P := P) (b := b u₀ p₀) (c := C0)
          (M := M) (B := B) (δ := δ) (s := -1) (u := u₀) (x := p₀.2)
          hα0 hαle hαP hM hble hτ₀ (by norm_num)
        have hW_nn : 0 ≤ W u₀ p₀.2 := by
          have hG_nn : 0 ≤ gaussBarrier A Cbar D0 P u₀ p₀.2 := by
            unfold gaussBarrier
            exact mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le)
              (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le
          have hL1_nn : 0 ≤ scaledLatTerm M Cbar R P δ 1 u₀ p₀.2 := by
            unfold scaledLatTerm latTerm
            exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
          have hL2_nn : 0 ≤ scaledLatTerm M Cbar R P δ (-1) u₀ p₀.2 := by
            unfold scaledLatTerm latTerm
            exact mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (Real.exp_pos _).le
          dsimp [W]
          linarith
        have hcW : c u₀ p₀ * W u₀ p₀.2 ≤ C0 * W u₀ p₀.2 :=
          mul_le_mul_of_nonneg_right hcle hW_nn
        dsimp only at hG_pde hL1_pde hL2_pde
        dsimp [W] at hcW ⊢
        linarith
      have hL_D_np : L_op D u₀ p₀ ≤ 0 := by
        rw [hL_D]
        linarith [hpdeH u₀ p₀ hmem₀.1.1 hu₀_h hmem₀.2]
      have hD_pos : 0 < D u₀ p₀ := by
        have hE_pos : 0 < E u₀ p₀ := by dsimp [Φ] at hpos; linarith
        exact pos_of_mul_pos_right hE_pos (Real.exp_pos _).le
      have hγc : 0 < γ - c u₀ p₀ := hγ_gt u₀ p₀ hmem₀.1.1 hu₀_h hmem₀.2
      have hcomb : L_op Φ u₀ p₀ + c u₀ p₀ * Φ u₀ p₀ =
          Real.exp (-γ * u₀) * (L_op D u₀ p₀ - (γ - c u₀ p₀) * D u₀ p₀) := by
        rw [hL_Φ]
        dsimp [Φ, E]
        ring
      rw [hcomb] at hmax_ineq
      have hneg : L_op D u₀ p₀ - (γ - c u₀ p₀) * D u₀ p₀ < 0 := by
        nlinarith [mul_pos hγc hD_pos]
      have hprod_neg : Real.exp (-γ * u₀) * (L_op D u₀ p₀ - (γ - c u₀ p₀) * D u₀ p₀) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      linarith
    have hΦ₁ : Φ u₁ p₁ ≤ 0 :=
      le_trans (hmax₀ (show (u₁, p₁) ∈ K from ⟨⟨hu₁_pos.le, le_rfl⟩, hp₁_abs⟩)) hΦ_nonpos
    have hmul : H u₁ p₁ - W u₁ p₁.2 ≤ ε * Real.exp (γ * u₁) := by
      dsimp [Φ, E, D] at hΦ₁
      have h1 : Real.exp (-γ * u₁) * (H u₁ p₁ - W u₁ p₁.2) ≤ ε := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (γ * u₁)).le
      have hcancel : Real.exp (γ * u₁) * (Real.exp (-γ * u₁) * (H u₁ p₁ - W u₁ p₁.2)) =
          H u₁ p₁ - W u₁ p₁.2 := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      rw [hcancel] at h2
      linarith
    dsimp [W] at hmul
    linarith
  have hstep_δ : ∀ δ > 0,
      H u₁ p₁ ≤ gaussBarrier A Cbar D0 P u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ 1 u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ (-1) u₁ p₁.2 := by
    intro δ hδ
    by_contra hgt
    push Not at hgt
    set gap : ℝ := H u₁ p₁ - (gaussBarrier A Cbar D0 P u₁ p₁.2 +
      scaledLatTerm M Cbar R P δ 1 u₁ p₁.2 + scaledLatTerm M Cbar R P δ (-1) u₁ p₁.2)
    have hgap : 0 < gap := sub_pos.mpr hgt
    set ε : ℝ := gap / (2 * Real.exp (γ * u₁))
    have hε : 0 < ε := div_pos hgap (mul_pos two_pos (Real.exp_pos _))
    have hbound := hstep δ hδ ε hε
    have heq : ε * Real.exp (γ * u₁) = gap / 2 := by
      dsimp [ε]
      field_simp [(Real.exp_pos (γ * u₁)).ne']
    linarith
  have htendL : ∀ s : ℝ, Tendsto (fun δ => scaledLatTerm M Cbar R P δ s u₁ p₁.2)
      (𝓝[>] (0 : ℝ)) (𝓝 (scaledLatTerm M Cbar R P 0 s u₁ p₁.2)) := by
    intro s
    have hcont_at : ContinuousAt (fun δ => scaledLatTerm M Cbar R P δ s u₁ p₁.2) 0 := by
      unfold scaledLatTerm latTerm
      refine continuousAt_const.mul ?_
      refine Real.continuous_exp.continuousAt.comp ?_
      refine continuousAt_const.div ?_ ?_
      · exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
      · simp only [add_zero]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hP_pos.ne') hu₁_pos.ne'
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have htend : Tendsto
      (fun δ => gaussBarrier A Cbar D0 P u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ 1 u₁ p₁.2 +
        scaledLatTerm M Cbar R P δ (-1) u₁ p₁.2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (gaussBarrier A Cbar D0 P u₁ p₁.2 +
        scaledLatTerm M Cbar R P 0 1 u₁ p₁.2 +
        scaledLatTerm M Cbar R P 0 (-1) u₁ p₁.2)) :=
    (tendsto_const_nhds.add (htendL 1)).add (htendL (-1))
  have hlim : H u₁ p₁ ≤ gaussBarrier A Cbar D0 P u₁ p₁.2 +
      scaledLatTerm M Cbar R P 0 1 u₁ p₁.2 +
      scaledLatTerm M Cbar R P 0 (-1) u₁ p₁.2 :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ => hstep_δ δ hδ)
  rw [gaussBarrier_eq_sqrt_div hD0] at hlim
  unfold scaledLatTerm latTerm at hlim
  have hsub1 : R - 1 * p₁.2 = R - p₁.2 := by ring
  have hsub2 : R - -1 * p₁.2 = R + p₁.2 := by ring
  rw [hsub1, hsub2, add_zero] at hlim
  linarith

end ProductTube

end GenericTypeI
