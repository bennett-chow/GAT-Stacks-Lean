/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative averaging of a slow-fast periodic function

Freeze the slow variable on each complete fast period. The two freezing errors
have the exact first-moment bound, with no derivative of the fast variable.
All integrals are the actual interval integrals of the given functions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set MeasureTheory
open scoped Interval NNReal
namespace intervalIntegral
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A linear pointwise error from the left endpoint gives the exact triangular
area bound for the actual interval integral. -/
theorem norm_integral_sub_const_le {f : ℝ → F} {a b L : ℝ} {c : F} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ x ∈ Icc a b, ‖f x - c‖ ≤ L * (x - a)) :
    ‖(∫ x in a..b, f x) - (b - a) • c‖ ≤ L * (b - a) ^ 2 / 2 := by
  have h := norm_integral_le_of_norm_le (f := fun x => f x - c)
    (g := fun x => L * (x - a)) (μ := volume) hab
    (Filter.Eventually.of_forall (fun x hx => hbound x ⟨hx.1.le, hx.2⟩))
    (((continuous_id.sub continuous_const).const_mul L).intervalIntegrable a b)
  rw [integral_sub hf intervalIntegrable_const, integral_const] at h
  rw [integral_const_mul, integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => a)
    (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, integral_const] at h
  simp only [smul_eq_mul] at h
  convert h using 1
  ring

omit [CompleteSpace F] in
/-- The actual fast-period average inherits the same slow-variable Lipschitz
constant, without requiring any fast-variable derivative. -/
theorem periodic_cell_average_lipschitzOnWith {G : ℝ → ℝ → F}
    {S : Set ℝ} (L : ℝ≥0)
    (hG : ∀ x ∈ S, Continuous (G x))
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ∀ ξ, ‖G x ξ - G y ξ‖ ≤ L * |x - y|) :
    LipschitzOnWith L (fun x => ∫ ξ in (0 : ℝ)..1, G x ξ) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, Real.dist_eq, ← integral_sub
    ((hG x hx).intervalIntegrable 0 1) ((hG y hy).intervalIntegrable 0 1)]
  have hb := norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun ξ => G x ξ - G y ξ)
    (C := (L : ℝ) * |x - y|) (fun ξ _ => by
      simpa only [Real.norm_eq_abs] using hLip x hx y hy ξ)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hb

omit [CompleteSpace F] in
private theorem periodic_cell_frozen_integral {g : ℝ → F} {k a : ℝ}
    (hk : 0 < k) (hg : Function.Periodic g 1) :
    (∫ x in a..(a + 1 / k), g (k * x)) = (1 / k) • ∫ ξ in (0 : ℝ)..1, g ξ := by
  rw [integral_comp_mul_left g hk.ne']
  have hb : k * (a + 1 / k) = k * a + 1 := by field_simp
  rw [hb, hg.intervalIntegral_add_eq (k * a) 0]
  simp only [zero_add, one_div]

/-- Quantitative averaging with an integer number of complete periods. The
constant is exactly `ell * L / k`, and no fast-variable derivative is assumed. -/
theorem norm_slow_fast_integral_sub_average_le
    (G : ℝ → ℝ → F) {ell k L : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    {n : ℕ} (hn : k * ell = n)
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) ell ×ˢ univ))
    (hper : ∀ x ∈ Icc (0 : ℝ) ell, Function.Periodic (G x) 1)
    (hLip : ∀ x ∈ Icc (0 : ℝ) ell, ∀ y ∈ Icc (0 : ℝ) ell, ∀ ξ,
      ‖G x ξ - G y ξ‖ ≤ L * |x - y|) :
    ‖(∫ x in (0 : ℝ)..ell, G x (k * x)) -
      ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G x ξ‖ ≤ ell * L / k := by
  let avg : ℝ → F := fun x => ∫ ξ in (0 : ℝ)..1, G x ξ
  have hrow (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ell) : Continuous (G x) := by
    apply continuousOn_univ.mp
    exact hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun ξ _ => ⟨hx, mem_univ ξ⟩)
  have havgLip : LipschitzOnWith ⟨L, hL⟩ avg (Icc (0 : ℝ) ell) :=
    periodic_cell_average_lipschitzOnWith ⟨L, hL⟩ hrow hLip
  have havg := havgLip.continuousOn
  have hosc : ContinuousOn (fun x => G x (k * x)) (Icc (0 : ℝ) ell) :=
    hG.comp (continuous_id.prodMk (continuous_const.mul continuous_id)).continuousOn
      (fun x hx => ⟨hx, mem_univ _⟩)
  let a : ℕ → ℝ := fun i => (i : ℝ) / k
  have hnend : a n = ell := by dsimp [a]; rw [← hn]; field_simp
  have hzero : a 0 = 0 := by simp [a]
  have hstep (i : ℕ) : a (i + 1) = a i + 1 / k := by simp [a, Nat.cast_add]; ring
  have hsub (i : ℕ) : a (i + 1) - a i = 1 / k := by rw [hstep]; ring
  have hab (i : ℕ) : a i ≤ a (i + 1) := by
    rw [hstep]
    exact le_add_of_nonneg_right (one_div_nonneg.mpr hk.le)
  have hcell (i : ℕ) (hi : i < n) : Icc (a i) (a (i + 1)) ⊆ Icc (0 : ℝ) ell := by
    intro x hx
    constructor
    · exact (div_nonneg (Nat.cast_nonneg i) hk.le).trans hx.1
    · apply hx.2.trans
      rw [← hnend]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hk.le
  have hoscInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun x => G x (k * x)) volume (a i) (a (i + 1)) :=
    (hosc.mono (hcell i hi)).intervalIntegrable_of_Icc (hab i)
  have havgInt (i : ℕ) (hi : i < n) :
      IntervalIntegrable avg volume (a i) (a (i + 1)) :=
    (havg.mono (hcell i hi)).intervalIntegrable_of_Icc (hab i)
  have hb (i : ℕ) (hi : i < n) :
      ‖(∫ x in a i..a (i + 1), G x (k * x)) -
        ∫ x in a i..a (i + 1), avg x‖ ≤ L / k ^ 2 := by
    have hai : a i ∈ Icc (0 : ℝ) ell := hcell i hi ⟨le_rfl, hab i⟩
    have hfreeze : Continuous (fun x => G (a i) (k * x)) :=
      (hrow (a i) hai).comp (continuous_const.mul continuous_id)
    have hfirst := norm_integral_sub_const_le (hab i)
      ((hoscInt i hi).sub (hfreeze.intervalIntegrable _ _))
      (c := 0) (L := L) (fun x hx => by
        simpa only [sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] using
          hLip x (hcell i hi hx) (a i) hai (k * x))
    simp only [integral_sub (hoscInt i hi) (hfreeze.intervalIntegrable _ _),
      smul_zero, sub_zero] at hfirst
    have hsecond := norm_integral_sub_const_le (hab i) (havgInt i hi)
      (c := avg (a i)) (L := L) (fun x hx => by
        have hh := havgLip.dist_le_mul x (hcell i hi hx) (a i) hai
        rw [dist_eq_norm, Real.dist_eq] at hh
        change ‖avg x - avg (a i)‖ ≤ L * |x - a i| at hh
        simpa only [abs_of_nonneg (sub_nonneg.mpr hx.1)] using hh)
    have hsame : (∫ x in a i..a (i + 1), G (a i) (k * x)) =
        (a (i + 1) - a i) • avg (a i) := by
      rw [hstep, periodic_cell_frozen_integral hk (hper (a i) hai)]
      simp only [add_sub_cancel_left, avg]
    rw [hsame] at hfirst
    have htri := dist_triangle (∫ x in a i..a (i + 1), G x (k * x))
      ((a (i + 1) - a i) • avg (a i)) (∫ x in a i..a (i + 1), avg x)
    simp only [dist_eq_norm] at htri
    rw [norm_sub_rev ((a (i + 1) - a i) • avg (a i))] at htri
    have he : L * (a (i + 1) - a i) ^ 2 / 2 +
        L * (a (i + 1) - a i) ^ 2 / 2 = L / k ^ 2 := by rw [hsub]; ring
    linarith
  have hsum₁ := sum_integral_adjacent_intervals hoscInt
  have hsum₂ := sum_integral_adjacent_intervals havgInt
  rw [hzero, hnend] at hsum₁ hsum₂
  change ‖(∫ x in (0 : ℝ)..ell, G x (k * x)) - ∫ x in (0 : ℝ)..ell, avg x‖ ≤ _
  rw [← hsum₁, ← hsum₂, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ Finset.range n, ((∫ x in a i..a (i + 1), G x (k * x)) -
        ∫ x in a i..a (i + 1), avg x)‖
        ≤ ∑ i ∈ Finset.range n, ‖(∫ x in a i..a (i + 1), G x (k * x)) -
          ∫ x in a i..a (i + 1), avg x‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, L / k ^ 2 :=
      Finset.sum_le_sum (fun i hi => hb i (Finset.mem_range.mp hi))
    _ = ell * L / k := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← hn]
      field_simp

/-- Integrating the actual averaging error over an additional finite measure
produces an integrable error and contributes exactly the reference mass. The
actual error must be measurable; no topology or smoothness on this parameter
space is required. -/
theorem integrable_slow_fast_error_and_norm_integral_le
    {P : Type*} [MeasurableSpace P] (μ : Measure P) [IsFiniteMeasure μ]
    (G : P → ℝ → ℝ → F) {ell k L : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    {n : ℕ} (hn : k * ell = n)
    (hG : ∀ p, ContinuousOn (Function.uncurry (G p)) (Icc (0 : ℝ) ell ×ˢ univ))
    (hper : ∀ p x, x ∈ Icc (0 : ℝ) ell → Function.Periodic (G p x) 1)
    (hLip : ∀ p x, x ∈ Icc (0 : ℝ) ell → ∀ y ∈ Icc (0 : ℝ) ell, ∀ ξ,
      ‖G p x ξ - G p y ξ‖ ≤ L * |x - y|)
    (hmeas : AEStronglyMeasurable (fun p => (∫ x in (0 : ℝ)..ell, G p x (k * x)) -
      ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ) μ) :
    Integrable (fun p => (∫ x in (0 : ℝ)..ell, G p x (k * x)) -
      ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ) μ ∧
    ‖∫ p, ((∫ x in (0 : ℝ)..ell, G p x (k * x)) -
      ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ) ∂μ‖ ≤
        (ell * L / k) * μ.real univ := by
  have hb : ∀ᵐ p ∂μ,
      ‖(∫ x in (0 : ℝ)..ell, G p x (k * x)) -
        ∫ x in (0 : ℝ)..ell, ∫ ξ in (0 : ℝ)..1, G p x ξ‖ ≤ ell * L / k :=
    Filter.Eventually.of_forall (fun p => norm_slow_fast_integral_sub_average_le
      (G p) hk hL hn (hG p) (hper p) (hLip p))
  exact ⟨(integrable_const (ell * L / k)).mono' hmeas hb,
    MeasureTheory.norm_integral_le_of_norm_le_const hb⟩

end intervalIntegral
