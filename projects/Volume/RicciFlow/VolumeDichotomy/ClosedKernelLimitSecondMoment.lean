/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! # Recovering a global kernel potential moment from compact observations

A sequence of chart tests may capture probability without being nested.
Uniform bounds for the second moments on these tests give a global square
integral, and hence an integrable potential for the entropy comparison.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

/-- Uniform second moments on measured pieces whose complements have mass
tending to zero give the same bound globally, even for nonnested pieces. -/
theorem closedKernel_square_integrable_of_exhausting_pieces {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hfm : AEStronglyMeasurable f μ)
    (C : ℕ → Set X) (hC : ∀ k, MeasurableSet (C k))
    (full : Tendsto (fun k => μ (C k)ᶜ) atTop (𝓝 0))
    (localSq : ∀ k, IntegrableOn (fun x => f x ^ 2) (C k) μ)
    {B : ℝ} (bound : ∀ᶠ k in atTop, (∫ x in C k, f x ^ 2 ∂μ) ≤ B) :
    MemLp f 2 μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ B := by
  classical
  let g (x : X) := f x ^ 2
  let G (k : ℕ) := (C k).indicator g
  have hG (k : ℕ) : Integrable (G k) μ := (integrable_indicator_iff (hC k)).mpr (localSq k)
  have nz (k : ℕ) (x : X) : 0 ≤ G k x := indicator_nonneg (fun y _ => sq_nonneg (f y)) x
  have normG (k : ℕ) : eLpNorm (G k) 1 μ = ENNReal.ofReal (∫ x in C k, g x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hG k).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hG k)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (nz k _), G, integral_indicator (hC k)]
  have conv : TendstoInMeasure μ G atTop g := by
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds full (fun _ => bot_le)
    intro k
    apply measure_mono
    intro x hx inside
    change ε ≤ edist ((C k).indicator g x) (g x) at hx
    rw [indicator_of_mem inside, edist_self] at hx
    exact hε.not_ge hx
  have finite := eLpNorm_le_of_tendstoInMeasure (p := 1)
    (bound.mono fun k hk => (normG k).trans_le (ENNReal.ofReal_le_ofReal hk))
    conv (fun k => (hG k).aestronglyMeasurable)
  have gm : AEStronglyMeasurable g μ := hfm.pow 2
  have gi : Integrable g μ := memLp_one_iff_integrable.mp
    (finite.trans_lt ENNReal.ofReal_lt_top)
  have normg : eLpNorm g 1 μ = ENNReal.ofReal (∫ x, g x ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm gm, ← ofReal_integral_norm_eq_lintegral_enorm gi]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x => Real.norm_of_nonneg (sq_nonneg (f x))
  have bpos : 0 ≤ B := by
    obtain ⟨k, hk⟩ := bound.exists
    exact (integral_nonneg (fun x => sq_nonneg (f x))).trans hk
  exact ⟨(memLp_two_iff_integrable_sq hfm).mpr gi,
    (ENNReal.ofReal_le_ofReal_iff bpos).mp (normg.symm.trans_le finite)⟩

end RicciFlow.VolumeDichotomy
