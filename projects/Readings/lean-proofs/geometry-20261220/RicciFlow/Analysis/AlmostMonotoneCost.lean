/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Integrable cost from a one-sided derivative bound

Let `Y` be differentiable on `(a, ∞)`, right continuous at `a` and bounded below on `(a, ∞)`.
If `Y' ≤ g - q` there, with `g` integrable on `(a, ∞)` and `q` measurable and nonnegative on
`(a, ∞)`, then `q` is integrable on `(a, ∞)`. No integrability of `q` is assumed.

Proof (Codex's argument in the review of #16): for `b > a` and the truncation `q_n = min(q⁺, n)`,
the increment bound on `[a, b]` gives `∫_a^b q_n ≤ Y(a) - inf Y + ∫ |g|`. Monotone convergence
removes `n`, and a directed union of the intervals `(a, a + k + 1]` removes `b`.

Right continuity at `a` is needed: on `(0, ∞)`, `Y = 1/T`, `g = 0`, `q = 1/T²` satisfy every
other hypothesis, but `q` is not integrable near `0`.

Motivation: on the volume dichotomy page, in the paragraph after (3.4), the choice `g = e` and
`q = d Z_P/T²` gives `∫₄^∞ Z_P(T) T⁻² dT < ∞`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

/-- If `Y` is bounded below on `(a, ∞)`, right continuous at `a`, and `Y' ≤ g - q` on `(a, ∞)`
with `g` integrable and `q ≥ 0` measurable, then `q` is integrable on `(a, ∞)`. -/
theorem integrableOn_of_hasDerivAt_le_sub {Y Y' g q : ℝ → ℝ} {a : ℝ}
    (hd : ∀ T ∈ Ioi a, HasDerivAt Y (Y' T) T) (hc : ContinuousWithinAt Y (Ici a) a)
    (hle : ∀ T ∈ Ioi a, Y' T ≤ g T - q T) (hg : IntegrableOn g (Ioi a))
    (hq : Measurable q) (hq0 : ∀ T ∈ Ioi a, 0 ≤ q T) (hb : BddBelow (Y '' Ioi a)) :
    IntegrableOn q (Ioi a) := by
  obtain ⟨m, hm⟩ := hb
  set C : ℝ := Y a - m + ∫ u in Ioi a, |g u| with hCdef
  -- truncations `q_n = min(q⁺, n)`
  set qn : ℕ → ℝ → ℝ := fun n t => min (max (q t) 0) n with hqndef
  have hqn_meas : ∀ n, Measurable (qn n) := fun n =>
    (hq.max measurable_const).min measurable_const
  have hqn0 : ∀ n t, 0 ≤ qn n t := fun n t => le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hqn_le : ∀ n t, a < t → qn n t ≤ q t := fun n t ht =>
    (min_le_left _ _).trans (max_eq_left (hq0 t ht)).le
  -- the truncated cost on `(a, b]` is at most `C`
  have key : ∀ n (b : ℝ), a < b → ∫ t in Ioc a b, qn n t ≤ C := by
    intro n b hab
    have hgI : IntegrableOn g (Icc a b) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (f := g)).2 (hg.mono_set Ioc_subset_Ioi_self)
    have hqI : IntegrableOn (qn n) (Icc a b) :=
      IntegrableOn.of_bound measure_Icc_lt_top (hqn_meas n).aestronglyMeasurable n
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (hqn0 n t)]; exact min_le_right _ _)
    have hcont : ContinuousOn Y (Icc a b) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxa
      · exact hc.mono Icc_subset_Ici_self
      · exact (hd x hxa).continuousAt.continuousWithinAt
    have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := Y')
      (φ := fun t => g t - qn n t) hab.le hcont (fun x hx => (hd x hx.1).hasDerivWithinAt)
      (hgI.sub hqI) (fun x hx => (hle x hx.1).trans (by linarith [hqn_le n x hx.1]))
    have hgi : IntervalIntegrable g volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hgI
    have hqi : IntervalIntegrable (qn n) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hqI
    rw [intervalIntegral.integral_sub hgi hqi, intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le] at h1
    have hgle : (∫ u in Ioc a b, g u) ≤ ∫ u in Ioi a, |g u| :=
      calc (∫ u in Ioc a b, g u) ≤ |∫ u in Ioc a b, g u| := le_abs_self _
        _ ≤ ∫ u in Ioc a b, |g u| := abs_integral_le_integral_abs
        _ ≤ ∫ u in Ioi a, |g u| :=
          setIntegral_mono_set hg.abs (Eventually.of_forall fun _ => abs_nonneg _)
            Ioc_subset_Ioi_self.eventuallyLE
    have hY : m ≤ Y b := hm ⟨b, hab, rfl⟩
    linarith
  -- pass to the lower integral of `q` on `(a, b]`
  have hsup : ∀ t, ⨆ n : ℕ, ENNReal.ofReal (qn n t) = ENNReal.ofReal (q t) := by
    intro t
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · calc ENNReal.ofReal (qn n t) ≤ ENNReal.ofReal (max (q t) 0) :=
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = ENNReal.ofReal (q t) := by
            rcases le_total (q t) 0 with h | h
            · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
            · rw [max_eq_left h]
    · obtain ⟨n, hn⟩ := exists_nat_ge (q t)
      refine le_iSup_of_le n ?_
      refine ENNReal.ofReal_le_ofReal ?_
      exact le_min (le_max_left _ _) hn
  have hIoc : ∀ b, a < b → ∫⁻ t in Ioc a b, ENNReal.ofReal (q t) ≤ ENNReal.ofReal C := by
    intro b hab
    have hmono : Monotone fun n : ℕ => fun t => ENNReal.ofReal (qn n t) :=
      fun i j hij t => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hij))
    simp_rw [← hsup]
    rw [lintegral_iSup (f := fun n t => ENNReal.ofReal (qn n t))
      (fun n => ENNReal.measurable_ofReal.comp (hqn_meas n)) hmono]
    refine iSup_le fun n => ?_
    have hqI : IntegrableOn (qn n) (Ioc a b) :=
      IntegrableOn.of_bound measure_Ioc_lt_top (hqn_meas n).aestronglyMeasurable n
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (hqn0 n t)]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hqI (Eventually.of_forall (hqn0 n))]
    exact ENNReal.ofReal_le_ofReal (key n b hab)
  -- remove `b` by a directed union
  have hU : (⋃ k : ℕ, Ioc a (a + k + 1)) = Ioi a := by
    refine iUnion_Ioc_eq_Ioi_self_iff.2 fun x hx => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (x - a)
    exact ⟨k, by linarith⟩
  have hdir : Directed (· ⊆ ·) fun k : ℕ => Ioc a (a + k + 1) :=
    Monotone.directed_le fun i j hij =>
      Ioc_subset_Ioc_right (by have := (Nat.cast_le (α := ℝ)).2 hij; linarith)
  have hlint : ∫⁻ t in Ioi a, ENNReal.ofReal (q t) ≤ ENNReal.ofReal C := by
    rw [← hU, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le fun k => hIoc _ (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi a)] q :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hq0)
  exact ⟨hq.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h0).2 (hlint.trans_lt ENNReal.ofReal_lt_top)⟩

end RicciFlow.Analysis
