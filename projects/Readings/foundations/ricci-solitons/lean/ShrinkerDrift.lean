/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutoffs and the sharp eigenvalue on a shrinker

The book supplies the geometric divergence, Hessian and curvature identities.
Here μ may be any measure for which the specified bounds hold.
-/

namespace RicciFlow.Geometry.ShrinkerDrift

open MeasureTheory Filter Set

/-- Remove a compact cutoff from Green's formula. The flux and the two
uncut terms have a common integrable majorant for their sum. -/
-- BEGIN READER remove_cutoff
theorem remove_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b d : X → ℝ} {q : ℕ → X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hd : Integrable d μ)
    (hm : ∀ j, AEStronglyMeasurable (q j) μ)
    (hbound : ∀ j x, |q j x| ≤ |a x| + |b x| + d x)
    (hfix : ∀ x, ∀ᶠ j in atTop, q j x = a x + b x)
    (hdiv : ∀ j, (∫ x, q j x ∂μ) = 0) :
    (∫ x, a x ∂μ) = -(∫ x, b x ∂μ) := by
  have h := tendsto_integral_of_dominated_convergence
    (f := fun x => a x + b x) _ hm ((ha.abs.add hb.abs).add hd)
    (fun j => ae_of_all μ fun x => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound j x)
    (ae_of_all μ fun x => tendsto_const_nhds.congr' ((hfix x).mono fun _ h => h.symm))
  simp only [hdiv, integral_add ha hb] at h
  exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique h tendsto_const_nhds)
-- END READER remove_cutoff

/-- The same absorption handles the gradient and the Hessian.
On each sublevel the localized energy E is at least the energy there.
The error coefficient D is bounded independently of the sublevel. -/
-- BEGIN READER finite_energy
theorem finite_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} {B D : ℝ} (hf : Measurable f) (hw : ∀ x, 0 ≤ w x)
    (hloc : ∀ r, IntegrableOn w {x | f x ≤ r} μ)
    (hcut : ∀ r : ℝ, ∃ E : ℝ, (∫ x in {x | f x ≤ r}, w x ∂μ) ≤ E ^ 2 ∧
      E ^ 2 ≤ B + 2 * D * E) : Integrable w μ := by
  let s := fun r : ℝ => {x | f x ≤ r}
  have hc : AECover μ atTop s :=
    ⟨ae_of_all _ fun x => eventually_ge_atTop (f x),
      fun _ => measurableSet_le hf measurable_const⟩
  apply hc.integrable_of_integral_bounded_of_nonneg_ae (2 * B + 4 * D ^ 2)
    hloc (ae_of_all _ hw)
  filter_upwards with r
  obtain ⟨E, hi, he⟩ := hcut r
  exact hi.trans (by nlinarith [sq_nonneg (E - 2 * D)])
-- END READER finite_energy

/-- In the direction V = grad u, J differentiates the drift pairing,
K differentiates half the squared gradient along grad f. -/
-- BEGIN READER weighted_bochner
theorem weighted_bochner {L H R P J F K G : ℝ}
    (hboch : L = 2 * H + 2 * R + 2 * P) (hprod : J = F + K)
    (hsol : R + F = G / 2) :
    L / 2 - K = H + (P - J) + G / 2 := by
  linarith
-- END READER weighted_bochner

/-- Outside a potential sublevel, mass is controlled by the moment.
Use w = u². For a family with bounded gradient energy the same B and G work. -/
-- BEGIN READER potential_tail
theorem potential_tail {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w f : X → ℝ} {r B G F : ℝ} (hr : 0 < r) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hw0 : ∀ x, 0 ≤ w x) (hw : Integrable w μ)
    (hi : Integrable (fun x => f x * w x) μ)
    (hm : (∫ x, f x * w x ∂μ) = F ^ 2)
    (hcut : F ^ 2 ≤ B + 2 * F * G) :
    (∫ x in {x | r < f x}, w x ∂μ) ≤ (2 * B + 4 * G ^ 2) / r := by
  rw [le_div_iff₀ hr, mul_comm, ← integral_const_mul]
  refine (setIntegral_mono_on (hw.const_mul r).integrableOn hi.integrableOn
    (measurableSet_lt measurable_const hf) ?_).trans ?_
  · intro x hx
    exact mul_le_mul_of_nonneg_right (le_of_lt hx) (hw0 x)
  · refine (setIntegral_le_integral hi
      (ae_of_all μ fun x => mul_nonneg (hf0 x) (hw0 x))).trans ?_
    rw [hm]
    nlinarith [sq_nonneg (F - 2 * G)]
-- END READER potential_tail

/-- The integrated weighted Bochner identity implies a gap and identifies
equality everywhere, using positivity on open sets. H is the squared
Hessian norm, E the positive gradient energy. -/
-- BEGIN READER spectral_rigidity
theorem spectral_rigidity {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] {H : X → ℝ} {E lam : ℝ}
    (hc : Continuous H) (hi : Integrable H μ) (hn : 0 ≤ H) (he : 0 < E)
    (hid : (∫ x, H x ∂μ) = (lam - 1 / 2) * E) :
    1 / 2 ≤ lam ∧ (lam = 1 / 2 ↔ ∀ x, H x = 0) := by
  have hp : 0 ≤ (lam - 1 / 2) * E := hid ▸ integral_nonneg hn
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left hp he), ?_⟩
  constructor
  · intro hl x
    by_contra h
    have hpos := integral_pos_of_integrable_nonneg_nonzero hc hi hn h
    rw [hid, hl, sub_self, zero_mul] at hpos
    exact lt_irrefl _ hpos
  · intro h
    simp only [h, integral_zero] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right he.ne')
-- END READER spectral_rigidity

end RicciFlow.Geometry.ShrinkerDrift
