/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section09

/-!
# Relative heat-density derivative bounds (Section 9, `heat-jets-without-potential`)

This file formalizes the conditional reduction of the uniform auxiliary lemma
`heat-jets-without-potential` (`GenericTypeI.Sec09RelativeHeatDensityDerivsStatement` in
`GenericTypeI/Statements/Section09.lean`, `paper/generic-type-i.tex`, lines 7795--7821) to its
two isolated analytic inputs:

* `ParabolicHarnackTimeComparison`: the constant-path Harnack inequality compared over the
  short parabolic time interval `[τ - 4ρ², τ]`, with a constant independent of `K` and `A`;
* `EuclideanHeatInteriorDerivativeBoundAt a b`: the Euclidean interior derivative estimate in
  a parabolic cylinder of spatial radius `2ρ` and time length `4ρ²`, with the natural scaling
  `ρ^(2a+b)`.

The spatial propagation `harnack_spatial_ratio` (integrating `LogGradientHarnackBound` along a
line segment) is proved **conditionally on the time comparison** `htime`; it is not the
unconditional Harnack ball-ratio bound.  The case `a = b = 0` of the interior estimate is proved
unconditionally.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace GenericTypeI

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ## The relative density `v = 1 - log (K / A)` -/

/-- The quantity `v = 1 - log (K/A)` of the manuscript (line 7801). -/
private def heatV (K : ℝ → R3 → ℝ) (A τ : ℝ) (x : R3) : ℝ :=
  1 - Real.log (K τ x / A)

private lemma heatV_ge_one {K : ℝ → R3 → ℝ} {A τ : ℝ} {x : R3}
    (hA : 0 < A) (hK : 0 < K τ x) (hKA : K τ x ≤ A) : 1 ≤ heatV K A τ x := by
  have hratio_pos : 0 < K τ x / A := div_pos hK hA
  have hratio_le : K τ x / A ≤ 1 := (div_le_one hA).mpr hKA
  have hlog : Real.log (K τ x / A) ≤ 0 := Real.log_nonpos hratio_pos.le hratio_le
  simp only [heatV]
  linarith

private lemma K_eq_A_mul_exp {K : ℝ → R3 → ℝ} {A τ : ℝ} {x : R3}
    (hA : 0 < A) (hK : 0 < K τ x) :
    K τ x = A * Real.exp (1 - heatV K A τ x) := by
  have hlog : Real.log (K τ x / A) = 1 - heatV K A τ x := by
    simp only [heatV]
    ring
  rw [← hlog, Real.exp_log (div_pos hK hA)]
  field_simp

private lemma ratio_eq_exp {K : ℝ → R3 → ℝ} {A u τ : ℝ} {x y : R3}
    (hA : 0 < A) (hKu : 0 < K u y) (hKτ : 0 < K τ x) :
    K u y / K τ x = Real.exp (heatV K A τ x - heatV K A u y) := by
  rw [K_eq_A_mul_exp (K := K) hA hKu, K_eq_A_mul_exp (K := K) (τ := τ) (x := x) hA hKτ]
  rw [mul_div_mul_left _ _ hA.ne']
  rw [← Real.exp_sub]
  ring_nf

/-- Localized form of `LogGradientHarnackBound` on a compact backward-time interval
`[τ0, τ1]` (spatially global flat specialization). -/
def LogGradientHarnackBoundOnTime (K : ℝ → R3 → ℝ) (A C τ0 τ1 : ℝ) : Prop :=
  ∀ (τ : ℝ), τ ∈ Set.Icc τ0 τ1 → ∀ x : R3, 0 < K τ x → K τ x ≤ A →
    ‖fderiv ℝ (fun y : R3 => Real.log (1 - Real.log (K τ y / A))) x‖ ≤ C

/-- Localized form of `ConstantPathHarnackBound` on a compact backward-time interval
`[τ0, τ1]` (spatially global flat specialization). -/
def ConstantPathHarnackBoundOnTime (K : ℝ → R3 → ℝ) (C τ0 τ1 : ℝ) : Prop :=
  ∀ (τ : ℝ), τ ∈ Set.Icc τ0 τ1 → ∀ u : ℝ, u ∈ Set.Icc τ0 τ → ∀ x : R3,
    -Real.log (K u x) - (3 / 2) * Real.log (4 * Real.pi * u) ≥
      Real.sqrt (τ / u) *
        (-Real.log (K τ x) - (3 / 2) * Real.log (4 * Real.pi * τ)) - C

/-- The global predicate implies the time-localized predicate on every compact backward-time
interval with positive left endpoint. -/
theorem logGradientHarnackBoundOnTime_of_global {K : ℝ → R3 → ℝ} {A C τ0 τ1 : ℝ}
    (h : LogGradientHarnackBound K A C) (hτ0 : 0 < τ0) :
    LogGradientHarnackBoundOnTime K A C τ0 τ1 := by
  intro τ hτ x hK hKA
  exact h τ x (lt_of_lt_of_le hτ0 hτ.1) hK hKA

/-- The global predicate implies the time-localized predicate on every compact backward-time
interval with positive left endpoint. -/
theorem constantPathHarnackBoundOnTime_of_global {K : ℝ → R3 → ℝ} {C τ0 τ1 : ℝ}
    (h : ConstantPathHarnackBound K C) (hτ0 : 0 < τ0) :
    ConstantPathHarnackBoundOnTime K C τ0 τ1 := by
  intro τ hτ u hu x
  exact h τ u x (lt_of_lt_of_le hτ0 hu.1) hu.2

/-! ## Smoothness of the mixed heat jet -/

universe uP uE uF

private lemma contDiff_iteratedFDeriv_slice
    {P : Type uP} {E : Type uE} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℕ) :
    ∀ {F : Type (max uE uF)} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : P → E → F),
      ContDiff ℝ ∞ (fun p : P × E => K p.1 p.2) →
      ContDiff ℝ ∞
        (fun p : P × E => iteratedFDeriv ℝ b (fun y => K p.1 y) p.2) := by
  induction b with
  | zero =>
      intro F _ _ K hK
      change ContDiff ℝ ∞
        (fun p : P × E => (continuousMultilinearCurryFin0 ℝ E F).symm (K p.1 p.2))
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.contDiff.comp hK
  | succ b ih =>
      intro F _ _ K hK
      let K' : P → E → (E →L[ℝ] F) := fun p y => fderiv ℝ (fun z => K p z) y
      have hK' : ContDiff ℝ ∞ (fun p : P × E => K' p.1 p.2) := by
        have hunc : ContDiff ℝ ∞
            (Function.uncurry (fun p : P × E => fun y : E => K p.1 y)) := by
          exact hK.comp (contDiff_fst.fst.prodMk contDiff_snd)
        simpa [Function.uncurry, K'] using
          (ContDiff.fderiv (𝕜 := ℝ) (f := fun p : P × E => fun y : E => K p.1 y)
            (g := fun p : P × E => p.2) hunc contDiff_snd (by simp))
      have hih := ih (F := E →L[ℝ] F) K' hK'
      convert (continuousMultilinearCurryRightEquiv' ℝ b E F).symm.toLinearIsometry.contDiff.comp
        hih using 1
      ext p
      rw [iteratedFDeriv_succ_eq_comp_right]
      rfl

private def sliceJet (K : ℝ → R3 → ℝ) (b : ℕ) :
    ℝ × R3 → (R3 [×b]→L[ℝ] ℝ) :=
  fun p => iteratedFDeriv ℝ b (fun y => K p.1 y) p.2

private lemma contDiff_sliceJet (K : ℝ → R3 → ℝ) (b : ℕ)
    (hK : ContDiff ℝ ∞ (fun p : ℝ × R3 => K p.1 p.2)) :
    ContDiff ℝ ∞ (sliceJet K b) :=
  contDiff_iteratedFDeriv_slice (P := ℝ) (E := R3) b K hK

private lemma continuous_mixedHeatJet (K : ℝ → R3 → ℝ) (a b : ℕ)
    (hK : ContDiff ℝ ∞ (fun p : ℝ × R3 => K p.1 p.2)) :
    Continuous (fun p : ℝ × R3 => mixedHeatJet K a b p.1 p.2) := by
  have hslice : ContDiff ℝ ∞ (sliceJet K b) := contDiff_sliceJet K b hK
  have hswap : ContDiff ℝ ∞ (fun p : R3 × ℝ => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hK' : ContDiff ℝ ∞ (fun p : R3 × ℝ => sliceJet K b (p.2, p.1)) := hslice.comp hswap
  have htau : ContDiff ℝ ∞
      (fun p : R3 × ℝ =>
        iteratedFDeriv ℝ a (fun τ' => sliceJet K b (τ', p.1)) p.2) :=
    contDiff_iteratedFDeriv_slice (P := R3) (E := ℝ) a
      (fun x τ => sliceJet K b (τ, x)) hK'
  have hswap' : ContDiff ℝ ∞ (fun p : ℝ × R3 => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hdt : ContDiff ℝ ∞
      (fun p : ℝ × R3 =>
        iteratedFDeriv ℝ a (fun τ' => sliceJet K b (τ', p.2)) p.1) := htau.comp hswap'
  simpa [mixedHeatJet, sliceJet] using hdt.continuous.norm

/-! ## The constant-path Harnack comparison in time -/

/-- The explicit time-comparison constant produced by the manuscript's argument on a compact
time interval `[τ0, τ1]`; the factor `max 1 ((K τ x) ^ (1/56))` in
`harnack_time_ratio` records the only term that is not uniform in an absolute bound for `K`. -/
private def harnackTimeConst (Ch τ1 : ℝ) : ℝ :=
  Real.exp (Ch + (3 / 2) * Real.log 2 +
    (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)))

private lemma harnack_time_log_le
    {K : ℝ → R3 → ℝ} {Ch u τ τ1 : ℝ} {x : R3}
    (hCh : ConstantPathHarnackBound K Ch)
    (hu : 0 < u) (huτ : u ≤ τ) (hτ1 : τ ≤ τ1)
    (hgap : τ / u ≤ 2)
    (hδ : Real.sqrt (τ / u) - 1 ≤ 1 / 56) :
    Real.log (K u x) ≤ Real.log (K τ x) +
        (Real.sqrt (τ / u) - 1) * Real.log (K τ x) +
        (Ch + (3 / 2) * Real.log 2 +
          (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1))) := by
  have hτpos : 0 < τ := lt_of_lt_of_le hu huτ
  have hH := hCh τ u x hu huτ
  set α : ℝ := Real.sqrt (τ / u) with hαdef
  set δ : ℝ := α - 1 with hδdef
  have hα_ge : 1 ≤ α := by
    rw [hαdef]
    apply Real.one_le_sqrt.mpr
    rw [one_le_div hu]
    exact huτ
  have hδ_nn : 0 ≤ δ := by linarith
  have hH' : Real.log (K u x) + (3 / 2) * Real.log (4 * Real.pi * u) ≤
      α * (Real.log (K τ x) + (3 / 2) * Real.log (4 * Real.pi * τ)) + Ch := by
    linarith
  have hlogτ_nonneg : 0 < 4 * Real.pi * τ := by positivity
  have hlogu_nonneg : 0 < 4 * Real.pi * u := by positivity
  have hτ1pos : 0 < τ1 := lt_of_lt_of_le hτpos hτ1
  have hlogτ1_nonneg : 0 < 4 * Real.pi * τ1 := by positivity
  have hlog_ratio : Real.log (τ / u) = Real.log τ - Real.log u :=
    Real.log_div hτpos.ne' hu.ne'
  have hlog4 : Real.log (4 * Real.pi * τ) - Real.log (4 * Real.pi * u) =
      Real.log τ - Real.log u := by
    have h4 : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    rw [Real.log_mul h4 hτpos.ne', Real.log_mul h4 hu.ne']
    ring
  have hlog_mono : Real.log (4 * Real.pi * τ) ≤ Real.log (4 * Real.pi * τ1) := by
    apply Real.log_le_log hlogτ_nonneg
    nlinarith [Real.pi_pos]
  have hlog_max : Real.log (4 * Real.pi * τ) ≤ max 0 (Real.log (4 * Real.pi * τ1)) :=
    hlog_mono.trans (le_max_right _ _)
  have hδ_log : δ * Real.log (4 * Real.pi * τ) ≤
      (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)) := by
    have hmax_nn : 0 ≤ max 0 (Real.log (4 * Real.pi * τ1)) := le_max_left _ _
    calc
      δ * Real.log (4 * Real.pi * τ) ≤ δ * max 0 (Real.log (4 * Real.pi * τ1)) :=
        mul_le_mul_of_nonneg_left hlog_max hδ_nn
      _ ≤ (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)) :=
        mul_le_mul_of_nonneg_right hδ hmax_nn
  have hlog_gap : Real.log (τ / u) ≤ Real.log 2 := by
    apply Real.log_le_log (div_pos hτpos hu)
    exact hgap
  have hmain : Real.log (K u x) ≤
      α * Real.log (K τ x) + (3 / 2) * δ * Real.log (4 * Real.pi * τ) +
        (3 / 2) * Real.log (τ / u) + Ch := by
    have hrewrite : (3 / 2) * (α * Real.log (4 * Real.pi * τ) -
        Real.log (4 * Real.pi * u)) =
        (3 / 2) * δ * Real.log (4 * Real.pi * τ) + (3 / 2) * Real.log (τ / u) := by
      have hα : α = 1 + δ := by linarith
      rw [hα]
      rw [show (1 + δ) * Real.log (4 * Real.pi * τ) - Real.log (4 * Real.pi * u) =
          (Real.log (4 * Real.pi * τ) - Real.log (4 * Real.pi * u)) +
            δ * Real.log (4 * Real.pi * τ) by ring]
      rw [hlog4, hlog_ratio]
      ring
    linarith
  have hαlog : α * Real.log (K τ x) = Real.log (K τ x) + δ * Real.log (K τ x) := by
    have hα : α = 1 + δ := by linarith
    rw [hα]
    ring
  calc
    Real.log (K u x) ≤ α * Real.log (K τ x) +
        (3 / 2) * δ * Real.log (4 * Real.pi * τ) +
        (3 / 2) * Real.log (τ / u) + Ch := hmain
    _ ≤ Real.log (K τ x) + δ * Real.log (K τ x) +
        (3 / 2) * ((1 / 56) * max 0 (Real.log (4 * Real.pi * τ1))) +
        (3 / 2) * Real.log 2 + Ch := by
      rw [hαlog]
      nlinarith [hδ_log, hlog_gap]
    _ = Real.log (K τ x) + δ * Real.log (K τ x) +
        (Ch + (3 / 2) * Real.log 2 +
          (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1))) := by
      ring


private lemma harnack_time_ratio
    {K : ℝ → R3 → ℝ} {Ch u τ τ1 : ℝ} {x : R3}
    (hCh : ConstantPathHarnackBound K Ch)
    (hu : 0 < u) (huτ : u ≤ τ) (hτ1 : τ ≤ τ1)
    (hgap : τ / u ≤ 2)
    (hδ : Real.sqrt (τ / u) - 1 ≤ 1 / 56)
    (hKu : 0 < K u x) (hKτ : 0 < K τ x) :
    K u x ≤ harnackTimeConst Ch τ1 * max 1 ((K τ x) ^ ((1 : ℝ) / 56)) * K τ x := by
  have hlog := harnack_time_log_le (x := x) hCh hu huτ hτ1 hgap hδ
  set δ : ℝ := Real.sqrt (τ / u) - 1 with hδdef
  have hδ_nn : 0 ≤ δ := by
    have : 1 ≤ Real.sqrt (τ / u) := by
      apply Real.one_le_sqrt.mpr
      rw [one_le_div hu]
      exact huτ
    linarith
  have hexp_le : K u x ≤ Real.exp (Real.log (K τ x) + δ * Real.log (K τ x) +
      (Ch + (3 / 2) * Real.log 2 +
        (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)))) :=
    (Real.log_le_iff_le_exp hKu).mp hlog
  have hδfac : Real.exp (δ * Real.log (K τ x)) ≤ max 1 ((K τ x) ^ ((1 : ℝ) / 56)) := by
    by_cases hpos : 0 < Real.log (K τ x)
    · have hle : δ * Real.log (K τ x) ≤ (1 / 56) * Real.log (K τ x) := by nlinarith
      have hexp : Real.exp (δ * Real.log (K τ x)) ≤
          Real.exp ((1 / 56) * Real.log (K τ x)) := Real.exp_le_exp.mpr hle
      have hrpow : Real.exp ((1 / 56) * Real.log (K τ x)) = (K τ x) ^ ((1 : ℝ) / 56) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log hKτ]
      rw [hrpow] at hexp
      exact hexp.trans (le_max_right _ _)
    · have hnonpos : Real.log (K τ x) ≤ 0 := le_of_not_gt hpos
      have hδlog : δ * Real.log (K τ x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hδ_nn hnonpos
      have hexp : Real.exp (δ * Real.log (K τ x)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact hδlog
      exact hexp.trans (le_max_left _ _)
  have hfac : Real.exp (Real.log (K τ x) + δ * Real.log (K τ x) +
      (Ch + (3 / 2) * Real.log 2 +
        (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)))) =
      harnackTimeConst Ch τ1 * Real.exp (δ * Real.log (K τ x)) * K τ x := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hKτ]
    simp only [harnackTimeConst]
    ring
  calc
    K u x ≤ Real.exp (Real.log (K τ x) + δ * Real.log (K τ x) +
        (Ch + (3 / 2) * Real.log 2 +
          (3 / 2) * (1 / 56) * max 0 (Real.log (4 * Real.pi * τ1)))) := hexp_le
    _ = harnackTimeConst Ch τ1 * Real.exp (δ * Real.log (K τ x)) * K τ x := hfac
    _ ≤ harnackTimeConst Ch τ1 * max 1 ((K τ x) ^ ((1 : ℝ) / 56)) * K τ x := by
      have hconst_pos : 0 < harnackTimeConst Ch τ1 := Real.exp_pos _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδfac hconst_pos.le) hKτ.le


private lemma contDiff_heatV_slice {K : ℝ → R3 → ℝ} {A u : ℝ}
    (hK : ContDiff ℝ ∞ (fun p : ℝ × R3 => K p.1 p.2))
    (hA : 0 < A) (hpos : ∀ x, 0 < K u x) :
    ContDiff ℝ ∞ (fun z : R3 => heatV K A u z) := by
  have hKu : ContDiff ℝ ∞ (fun z : R3 => K u z) :=
    hK.comp (contDiff_const.prodMk contDiff_id)
  have hratio : ContDiff ℝ ∞ (fun z : R3 => K u z / A) := hKu.div_const A
  have hlog : ContDiff ℝ ∞ (fun z : R3 => Real.log (K u z / A)) :=
    hratio.log (fun z => div_ne_zero (ne_of_gt (hpos z)) hA.ne')
  exact contDiff_const.sub hlog


/-- If the value of `K` at `(u,x)` is at most `Ctime` times its value at `(τ,x)`, then the
logarithmic-gradient Harnack bound propagates this comparison to every `y` in the spatial ball
of radius `2ρ`, provided `2 Cg ρ (1+v) ≤ 1/2`.  This is the spatial half of the manuscript's
Harnack comparison (line 7811: integrate `|∇ log v| ≤ C` along a line segment). -/
private lemma harnack_spatial_ratio
    {K : ℝ → R3 → ℝ} {A Cg Ctime ρ τ u : ℝ} {x y : R3}
    (hK : ContDiff ℝ ∞ (fun p : ℝ × R3 => K p.1 p.2))
    (hA : 0 < A) (hCg : 0 < Cg)
    (hgrad : LogGradientHarnackBound K A Cg)
    (hpos : ∀ τ x, 0 < τ → 0 < K τ x)
    (hKA : ∀ τ x, 0 < τ → K τ x ≤ A)
    (hτ : 0 < τ) (hρ : 0 < ρ)
    (hu : 0 < u)
    (htime : K u x ≤ Ctime * K τ x)
    (hscale : 2 * Cg * ρ * (1 + heatV K A τ x) ≤ 1 / 2)
    (hy : dist y x < 2 * ρ) :
    K u y ≤ Real.exp (max 0 (Real.log Ctime) + 1 / 2) * K τ x := by
  set vτ : ℝ := heatV K A τ x with hvτ
  set vx : ℝ := heatV K A u x with hvx
  set vy : ℝ := heatV K A u y with hvy
  set D : ℝ := max 0 (Real.log Ctime) with hD
  have hvτ_ge : 1 ≤ vτ := heatV_ge_one hA (hpos τ x hτ) (hKA τ x hτ)
  have hvx_pos : 0 < vx := lt_of_lt_of_le zero_lt_one (heatV_ge_one hA (hpos u x hu) (hKA u x hu))
  have hvy_pos : 0 < vy := lt_of_lt_of_le zero_lt_one (heatV_ge_one hA (hpos u y hu) (hKA u y hu))
  have hKτ : 0 < K τ x := hpos τ x hτ
  have hKu : 0 < K u x := hpos u x hu
  have hKuy : 0 < K u y := hpos u y hu
  -- Time comparison in terms of `v`.
  have hratio : K u x / K τ x ≤ Ctime := by
    rw [div_le_iff₀ hKτ]
    exact htime
  have hexp_le : Real.exp (vτ - vx) ≤ Ctime := by
    rw [← ratio_eq_exp hA hKu hKτ]
    exact hratio
  have hlog_le : vτ - vx ≤ Real.log Ctime := by
    have := Real.log_le_log (Real.exp_pos (vτ - vx)) hexp_le
    rwa [Real.log_exp] at this
  have hvx_ge : vτ - D ≤ vx := by
    have hDge : Real.log Ctime ≤ D := le_max_right _ _
    linarith
  -- Spatial Lipschitz bound for `log v`.
  have hVcont : ContDiff ℝ ∞ (fun z : R3 => heatV K A u z) :=
    contDiff_heatV_slice hK hA (fun z => hpos u z hu)
  have hlogVcont : ContDiff ℝ ∞ (fun z : R3 => Real.log (heatV K A u z)) :=
    hVcont.log (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one
      (heatV_ge_one hA (hpos u z hu) (hKA u z hu))))
  have hdiff : ∀ z ∈ Metric.ball x (2 * ρ),
      DifferentiableAt ℝ (fun z : R3 => Real.log (heatV K A u z)) z :=
    fun z _ => hlogVcont.differentiable (by simp) |>.differentiableAt
  have hbound : ∀ z ∈ Metric.ball x (2 * ρ),
      ‖fderiv ℝ (fun z : R3 => Real.log (heatV K A u z)) z‖ ≤ Cg := by
    intro z _
    simpa [heatV] using hgrad u z hu (hpos u z hu) (hKA u z hu)
  have hxball : x ∈ Metric.ball x (2 * ρ) := by
    rw [Metric.mem_ball, dist_self]
    positivity
  have hyball : y ∈ Metric.ball x (2 * ρ) := Metric.mem_ball.mpr hy
  have hmv := (convex_ball x (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound hxball hyball
  have habs : |Real.log vy - Real.log vx| ≤ Cg * dist y x := by
    simpa [Real.norm_eq_abs, hvx, hvy, dist_eq_norm] using hmv
  have hlog_ge : Real.log vx - Cg * dist y x ≤ Real.log vy := by
    have h1 := (abs_le.mp habs).1
    linarith
  have hdist_nonneg : 0 ≤ dist y x := dist_nonneg
  have hexp_ge : 1 - Cg * dist y x ≤ Real.exp (-(Cg * dist y x)) := by
    have h := Real.add_one_le_exp (-(Cg * dist y x))
    linarith
  have hvy_ge : vy ≥ vx * (1 - Cg * dist y x) := by
    have h := Real.exp_le_exp.mpr hlog_ge
    -- `exp (log vy) ≥ exp (log vx - a)`
    have hvy_eq : Real.exp (Real.log vy) = vy := Real.exp_log hvy_pos
    have hvx_eq : Real.exp (Real.log vx) = vx := Real.exp_log hvx_pos
    have hsplit : Real.exp (Real.log vx - Cg * dist y x) =
        vx * Real.exp (-(Cg * dist y x)) := by
      rw [Real.exp_sub, hvx_eq, Real.exp_neg]
      field_simp
    rw [hvy_eq, hsplit] at h
    have hnn : 0 ≤ vx := hvx_pos.le
    exact le_trans (mul_le_mul_of_nonneg_left hexp_ge hnn) h
  have ha_nn : 0 ≤ Cg * dist y x := mul_nonneg hCg.le hdist_nonneg
  have ha_le : Cg * dist y x ≤ 1 / 2 := by
    have hdist_le : dist y x ≤ 2 * ρ := hy.le
    have h1 : Cg * dist y x ≤ Cg * (2 * ρ) :=
      mul_le_mul_of_nonneg_left hdist_le hCg.le
    have h2 : Cg * (2 * ρ) * (1 + vτ) ≤ 1 / 2 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hscale
    have h3 : Cg * (2 * ρ) ≤ Cg * (2 * ρ) * (1 + vτ) := by
      have h4 : 1 ≤ 1 + vτ := by linarith
      nlinarith [mul_nonneg (mul_nonneg hCg.le hρ.le) (sub_nonneg.mpr h4)]
    linarith
  have hvy_ge' : vτ - D - 1 / 2 ≤ vy := by
    by_cases hcase : 0 < vτ - D
    · have h1 : (vτ - D) * (1 - Cg * dist y x) ≤ vy := by
        exact le_trans (mul_le_mul_of_nonneg_right hvx_ge (by linarith)) hvy_ge
      have h2 : vτ - D - (Cg * dist y x) * vτ ≤
          (vτ - D) * (1 - Cg * dist y x) := by
        have hDnn : 0 ≤ D := le_max_left _ _
        nlinarith [mul_nonneg ha_nn hDnn]
      have h3 : (Cg * dist y x) * vτ ≤ 1 / 2 := by
        have h4 : vτ ≤ 1 + vτ := by linarith
        have h5 : (Cg * dist y x) * vτ ≤ (Cg * dist y x) * (1 + vτ) :=
          mul_le_mul_of_nonneg_left h4 ha_nn
        have h6 : (Cg * dist y x) * (1 + vτ) ≤ (1 / 2) * (1 + vτ) :=
          mul_le_mul_of_nonneg_right ha_le (by linarith)
        -- `hscale` gives the sharper bound `Cg * dist * (1+vτ) ≤ 1/2`, not `(1/2)*(1+vτ)`.
        have h7 : (Cg * dist y x) * (1 + vτ) ≤ 1 / 2 := by
          have hdist_le : dist y x ≤ 2 * ρ := hy.le
          have h8 : Cg * dist y x ≤ Cg * (2 * ρ) :=
            mul_le_mul_of_nonneg_left hdist_le hCg.le
          have h9 : Cg * (2 * ρ) * (1 + vτ) ≤ 1 / 2 := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using hscale
          have h10 : (Cg * dist y x) * (1 + vτ) ≤
              (Cg * (2 * ρ)) * (1 + vτ) :=
            mul_le_mul_of_nonneg_right h8 (by linarith)
          linarith
        linarith
      linarith
    · have hnonpos : vτ - D ≤ 0 := le_of_not_gt hcase
      linarith
  have hfinal : vτ - vy ≤ D + 1 / 2 := by linarith
  have hratio_final : K u y / K τ x ≤ Real.exp (D + 1 / 2) := by
    rw [ratio_eq_exp hA hKuy hKτ]
    exact Real.exp_le_exp.mpr hfinal
  calc
    K u y = (K u y / K τ x) * K τ x := by field_simp
    _ ≤ Real.exp (D + 1 / 2) * K τ x :=
      mul_le_mul_of_nonneg_right hratio_final hKτ.le
    _ = Real.exp (max 0 (Real.log Ctime) + 1 / 2) * K τ x := by rw [hD]


/-! ## The two isolated analytic inputs and conditional reduction -/

/-- The Euclidean interior derivative estimate in a parabolic cylinder of spatial radius `2ρ`
and time length `4ρ²`, with the scaling `ρ^(2a+b)`.  This is the second analytic input of the
manuscript's proof (line 7818: "interior estimates in the rescaled unit box").  It is isolated
here so that the main estimate can be reduced to it without introducing an additional
assumption. -/
def EuclideanHeatInteriorDerivativeBoundAt (a b : ℕ) : Prop :=
  ∀ (τ0 τ1 : ℝ), 0 < τ0 → τ0 < τ1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℝ → R3 → ℝ) (M ρ τ : ℝ) (x : R3),
        0 < ρ → 0 < M → τ ∈ Set.Icc τ0 τ1 →
        4 * ρ ^ 2 ≤ τ / 2 →
        ContDiff ℝ ∞ (fun p : ℝ × R3 => K p.1 p.2) →
        IsEuclideanConjugateHeatDensity K →
        (∀ (u : ℝ) (y : R3), u ∈ Set.Icc (τ - 4 * ρ ^ 2) τ →
          y ∈ Metric.ball x (2 * ρ) → 0 ≤ K u y ∧ K u y ≤ M) →
        mixedHeatJet K a b τ x * ρ ^ (2 * a + b) ≤ C * M

/-- The `a = b = 0` case of the interior estimate, proved unconditionally: no derivative is
taken, so the value bound `K ≤ M` suffices. -/
theorem euclideanHeatInteriorDerivativeBoundAt_zero_zero :
    EuclideanHeatInteriorDerivativeBoundAt 0 0 := by
  intro τ0 τ1 hτ0 hτ1
  refine ⟨1, one_pos, ?_⟩
  intro K M ρ τ x hρ hM hτ hbox hK hheat hbound
  have hxmem : x ∈ Metric.ball x (2 * ρ) := by
    rw [Metric.mem_ball, dist_self]
    positivity
  have hτbox : τ ∈ Set.Icc (τ - 4 * ρ ^ 2) τ := by
    refine ⟨?_, le_rfl⟩
    nlinarith [sq_nonneg ρ]
  have hKnonneg : 0 ≤ K τ x := (hbound τ x hτbox hxmem).1
  have hval : mixedHeatJet K 0 0 τ x = K τ x := by
    simp [mixedHeatJet, Real.norm_eq_abs, abs_of_nonneg hKnonneg]
  have hle : K τ x ≤ M := (hbound τ x hτbox hxmem).2
  rw [hval]
  simpa using hle


/-- The time half of the parabolic Harnack comparison: on the short interval
`[τ - 4ρ², τ]`, the value at the centre is comparable to the value at time `τ`, with a constant
independent of `K` and `A`.  The smallness conditions `200ρ² ≤ τ` and
`2 Cg ρ (1+v) ≤ 1/2` are the ones used in the main estimate; `v = 1 - log (K/A)`. -/
def ParabolicHarnackTimeComparison : Prop :=
  ∀ (Cg Ch : ℝ), 0 < Cg → 0 < Ch →
  ∀ (τ0 τ1 : ℝ), 0 < τ0 → τ0 < τ1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℝ → R3 → ℝ) (A : ℝ), 0 < A →
        (∀ τ x, 0 < τ → 0 < K τ x ∧ K τ x ≤ A) →
        LogGradientHarnackBound K A Cg →
        ConstantPathHarnackBound K Ch →
        ∀ (τ ρ : ℝ) (x : R3),
          τ ∈ Set.Icc τ0 τ1 → 0 < ρ → 200 * ρ ^ 2 ≤ τ →
          2 * Cg * ρ * (1 + (1 - Real.log (K τ x / A))) ≤ 1 / 2 →
          ∀ u : ℝ, τ - 4 * ρ ^ 2 ≤ u → u ≤ τ → K u x ≤ C * K τ x

/-- The conditional uniform estimate: assuming the time comparison and the Euclidean interior
derivative estimate, the manuscript's uniform conclusion follows.  The proof performs exactly
the two steps of lines 7805--7821: the Harnack ball comparison (the spatial propagation
`harnack_spatial_ratio` is conditional on its `htime` input) and the rescaled interior
estimate. -/
theorem sec09_relative_heat_density_derivs_flat_of_inputs
    (hTime : ParabolicHarnackTimeComparison)
    (hInt : ∀ a b : ℕ, EuclideanHeatInteriorDerivativeBoundAt a b) :
    Sec09RelativeHeatDensityDerivsFlatStatement := by
  intro a b τ0 τ1 r Cg Ch hτ0 hτ1 hr hCg hCh
  obtain ⟨Ctime, hCtime, hTimeBound⟩ := hTime Cg Ch hCg hCh τ0 τ1 hτ0 hτ1
  obtain ⟨Cint, hCint, hIntBound⟩ := hInt a b τ0 τ1 hτ0 hτ1
  set m : ℝ := min (r / 2) (min (Real.sqrt (τ0 / 2)) (1 / (4 * Cg))) with hm
  have hm_pos : 0 < m := by
    rw [hm]
    apply lt_min (by positivity)
    apply lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hm_le_r : m ≤ r / 2 := by rw [hm]; exact min_le_left _ _
  have hm_le_tau : m ≤ Real.sqrt (τ0 / 2) := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hm_le_Cg : m ≤ 1 / (4 * Cg) := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  let Cmain : ℝ := Cint * Real.exp (max 0 (Real.log Ctime) + 1 / 2) *
    (100 / m) ^ (2 * a + b)
  have hCmain_pos : 0 < Cmain := by
    dsimp [Cmain]
    positivity
  refine ⟨max 1 Cmain, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Kset U hKset hU hne hsub hbuf K A hA hpos hgrad hconst hK hheat τ x hτ hx
  have hτpos : 0 < τ := lt_of_lt_of_le hτ0 hτ.1
  have hKτ : 0 < K τ x := (hpos τ x hτpos).1
  have hKA : K τ x ≤ A := (hpos τ x hτpos).2
  set v : ℝ := 1 - Real.log (K τ x / A) with hv
  have hv_ge : 1 ≤ v := heatV_ge_one hA hKτ hKA
  set ρ : ℝ := (1 / 100) * m / (1 + v) with hρ
  have hv1_pos : 0 < 1 + v := by linarith
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have h2ρr : 2 * ρ ≤ r := by
    have h1 : ρ ≤ (1 / 100) * (r / 2) / (1 + v) := by
      dsimp [ρ]
      gcongr
    have h2 : (1 / 100) * (r / 2) / (1 + v) ≤ r / 2 := by
      rw [div_le_iff₀ hv1_pos]
      nlinarith [hr]
    linarith
  have h200 : 200 * ρ ^ 2 ≤ τ := by
    have h1 : ρ ^ 2 ≤ ((1 / 100) * Real.sqrt (τ0 / 2) / (1 + v)) ^ 2 := by
      dsimp [ρ]
      gcongr
    have h2 : ((1 / 100) * Real.sqrt (τ0 / 2) / (1 + v)) ^ 2 ≤ τ0 / 20000 := by
      have hsqrt_sq : (Real.sqrt (τ0 / 2)) ^ 2 = τ0 / 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, mul_pow]
      rw [hsqrt_sq]
      have hden : 1 ≤ (1 + v) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hτ0]
    have h3 : ρ ^ 2 ≤ τ0 / 20000 := h1.trans h2
    nlinarith [h3, hτ.1]
  have hscale : 2 * Cg * ρ * (1 + v) ≤ 1 / 2 := by
    have h1 : ρ ≤ (1 / 100) * (1 / (4 * Cg)) / (1 + v) := by
      dsimp [ρ]
      gcongr
    have h2 : 2 * Cg * ((1 / 100) * (1 / (4 * Cg)) / (1 + v)) * (1 + v) = 1 / 200 := by
      field_simp [hCg.ne', hv1_pos.ne']
      ring
    have h3 : 2 * Cg * ρ * (1 + v) ≤ 2 * Cg * ((1 / 100) * (1 / (4 * Cg)) / (1 + v)) *
        (1 + v) := by
      gcongr
    linarith
  have htime : ∀ u : ℝ, τ - 4 * ρ ^ 2 ≤ u → u ≤ τ → K u x ≤ Ctime * K τ x :=
    fun u hu huτ => hTimeBound K A hA hpos hgrad hconst τ ρ x hτ hρ_pos h200 hscale u hu huτ
  set M : ℝ := Real.exp (max 0 (Real.log Ctime) + 1 / 2) * K τ x with hM
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hbox : ∀ (u : ℝ) (y : R3), u ∈ Set.Icc (τ - 4 * ρ ^ 2) τ →
      y ∈ Metric.ball x (2 * ρ) → 0 ≤ K u y ∧ K u y ≤ M := by
    intro u y hu hy
    have hu_pos : 0 < u := by
      have h4 : 4 * ρ ^ 2 ≤ τ / 50 := by nlinarith
      linarith [hu.1]
    have hsp := harnack_spatial_ratio hK hA hCg hgrad (fun τ x hτ => (hpos τ x hτ).1)
      (fun τ x hτ => (hpos τ x hτ).2)
      hτpos hρ_pos hu_pos (htime u hu.1 hu.2) hscale hy
    exact ⟨(hpos u y hu_pos).1.le, by simpa [M] using hsp⟩
  have hjet := hIntBound K M ρ τ x hρ_pos hM_pos hτ (by nlinarith) hK hheat hbox
  have hρN_pos : 0 < ρ ^ (2 * a + b) := pow_pos hρ_pos _
  have hratio : mixedHeatJet K a b τ x / K τ x ≤
      Cint * Real.exp (max 0 (Real.log Ctime) + 1 / 2) * (1 / ρ) ^ (2 * a + b) := by
    have h1 : mixedHeatJet K a b τ x ≤ Cint * M / ρ ^ (2 * a + b) :=
      (le_div_iff₀ hρN_pos).mpr hjet
    rw [div_le_iff₀ hKτ]
    calc
      mixedHeatJet K a b τ x ≤ Cint * M / ρ ^ (2 * a + b) := h1
      _ = Cint * Real.exp (max 0 (Real.log Ctime) + 1 / 2) *
            (1 / ρ) ^ (2 * a + b) * K τ x := by
        rw [hM, one_div_pow]
        field_simp [hρN_pos.ne', hKτ.ne']
  have hρinv : 1 / ρ = 100 * (1 + v) / m := by
    rw [hρ]
    field_simp [hm_pos.ne', hv1_pos.ne']
  have hpow_eq : Cint * Real.exp (max 0 (Real.log Ctime) + 1 / 2) *
      (1 / ρ) ^ (2 * a + b) ≤ Cmain * (1 + v) ^ (2 * a + b) := by
    rw [hρinv]
    have hsplit : 100 * (1 + v) / m = (100 / m) * (1 + v) := by
      field_simp [hm_pos.ne']
    rw [hsplit, mul_pow]
    dsimp [Cmain]
    exact le_of_eq (by ring)
  have hpow_nn : 0 ≤ (1 + v) ^ (2 * a + b) := pow_nonneg hv1_pos.le _
  calc
    mixedHeatJet K a b τ x / K τ x
        ≤ Cint * Real.exp (max 0 (Real.log Ctime) + 1 / 2) *
            (1 / ρ) ^ (2 * a + b) := hratio
    _ ≤ Cmain * (1 + v) ^ (2 * a + b) := hpow_eq
    _ ≤ max 1 Cmain * (1 + v) ^ (2 * a + b) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpow_nn
    _ = max 1 Cmain * (1 + (1 - Real.log (K τ x / A))) ^ (2 * a + b) := by rw [hv]


/-- The time comparison in the regime `K τ x ≤ 1`.  In this case the factor
`K τ x ^ (1/56)` in `harnack_time_ratio` is at most one, so the constant is independent of
`K` and `A`.  This proves only the displayed regime: it is **not** a proof of
`ParabolicHarnackTimeComparison` (whose definition has no `K τ x ≤ 1` hypothesis) and is not a
non-vacuity witness for that definition. -/
theorem parabolicHarnackTimeComparison_of_le_one :
    ∀ (Cg Ch : ℝ), 0 < Cg → 0 < Ch →
    ∀ (τ0 τ1 : ℝ), 0 < τ0 → τ0 < τ1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : ℝ → R3 → ℝ) (A : ℝ), 0 < A →
          (∀ τ x, 0 < τ → 0 < K τ x ∧ K τ x ≤ A) →
          LogGradientHarnackBound K A Cg →
          ConstantPathHarnackBound K Ch →
          ∀ (τ ρ : ℝ) (x : R3),
            τ ∈ Set.Icc τ0 τ1 → 0 < ρ → 200 * ρ ^ 2 ≤ τ →
            2 * Cg * ρ * (1 + (1 - Real.log (K τ x / A))) ≤ 1 / 2 →
            K τ x ≤ 1 →
            ∀ u : ℝ, τ - 4 * ρ ^ 2 ≤ u → u ≤ τ → K u x ≤ C * K τ x := by
  intro Cg Ch hCg hCh τ0 τ1 hτ0 hτ1
  refine ⟨harnackTimeConst Ch τ1, Real.exp_pos _, ?_⟩
  intro K A hA hpos hgrad hconst τ ρ x hτ hρ h200 hscale hKτle u hu huτ
  have hτpos : 0 < τ := lt_of_lt_of_le hτ0 hτ.1
  have hτ1ge : τ ≤ τ1 := hτ.2
  have h4ρ : 4 * ρ ^ 2 ≤ τ / 50 := by nlinarith
  have hu_pos : 0 < u := by nlinarith [hu]
  have hτu_le : τ / u ≤ 50 / 49 := by
    rw [div_le_iff₀ hu_pos]
    nlinarith
  have hgap : τ / u ≤ 2 := hτu_le.trans (by norm_num)
  have hsqrt_le : Real.sqrt (τ / u) ≤ 57 / 56 := by
    have h1 : Real.sqrt (τ / u) ≤ Real.sqrt (50 / 49) := Real.sqrt_le_sqrt hτu_le
    have h2 : Real.sqrt (50 / 49) ≤ Real.sqrt ((57 / 56) ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    have h3 : Real.sqrt ((57 / 56) ^ 2) = 57 / 56 := Real.sqrt_sq (by norm_num)
    linarith
  have hδ : Real.sqrt (τ / u) - 1 ≤ 1 / 56 := by linarith
  have hKu : 0 < K u x := (hpos u x hu_pos).1
  have hKτ : 0 < K τ x := (hpos τ x hτpos).1
  have hmax : max 1 ((K τ x) ^ ((1 : ℝ) / 56)) = 1 := by
    apply max_eq_left
    exact Real.rpow_le_one hKτ.le hKτle (by norm_num)
  have h := harnack_time_ratio (K := K) (Ch := Ch) (u := u) (τ := τ) (τ1 := τ1)
    (x := x) hconst hu_pos huτ hτ1ge hgap hδ hKu hKτ
  rw [hmax] at h
  simpa using h

end GenericTypeI
