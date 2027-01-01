/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CorrectedMeans
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Upgrading an initial trace in measure with submeans and a lower clock -/

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {X Y I : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  {ρ : Measure X} {f : I → X → ℝ} {g : X → ℝ} {q : X → Y} {p : Filter I}

/-- An upper excursion has vanishing measure at any fixed height. -/
theorem TendstoInMeasure.positive_excursions [IsFiniteMeasure ρ]
    (tr : TendstoInMeasure ρ f p g) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun i => ρ.real {x | d ≤ max (f i x - g x) 0}) p (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp
    (tendstoInMeasure_iff_norm.mp tr d hd)
  rw [ENNReal.toReal_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg)
  intro i
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change d ≤ max (f i x - g x) 0 at hx
  change d ≤ ‖f i x - g x‖
  rw [Real.norm_eq_abs]
  exact ((le_max_iff.mp hx).resolve_right hd.not_ge).trans (le_abs_self _)

/-- A local mean with a patch-dependent density bound rules out moving
upper peaks. The bound on the functions is only one-sided. -/
theorem TendstoInMeasure.upper_of_submeans [CompactSpace Y] [IsFiniteMeasure ρ]
    (tr : TendstoInMeasure ρ f p g)
    (means : HasTraceMeans p q ρ g (fun t _ => f t))
    (mg : Measurable g) {B : ℝ} (hb : 0 < B)
    (bound : ∀ᶠ t in p, Measurable (f t) ∧ ∀ z, f t z - g z ≤ B)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ t in p, ∀ x, f t x ≤ g x + ε := by
  let d := ε / 4
  have hd : 0 < d := by unfold d; positivity
  let good := fun A : Set Y => ∀ᶠ t in p, ∀ x, q x ∈ A → f t x ≤ g x + ε
  suffices done : good univ from done.mono fun _ h x => h x trivial
  refine isCompact_univ.induction_on (p := good) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ h => h.elim
  · intro A D sub small
    exact small.mono fun _ h x hx => h x (sub hx)
  · intro A D h₁ h₂
    filter_upwards [h₁, h₂] with t ha hb'
    exact fun x hx => hx.elim (ha x) (hb' x)
  intro y _
  obtain ⟨W, hw, C, hc, data⟩ := means d hd y
  refine ⟨W, mem_nhdsWithin_of_mem_nhds hw, ?_⟩
  have small := (tr.positive_excursions hd).eventually
    (gt_mem_nhds (show 0 < (d / B) / C by positivity))
  filter_upwards [small, data, bound] with t tail patch big
  intro x hx
  obtain ⟨σ, prob, dom, osc, int, mean⟩ := patch 0 x hx
  have h := upper_of_submean_tail hd big.1 mg big.2 osc int mean
  have cost := (dom _).trans_lt ((lt_div_iff₀' hc).mp tail)
  have room := (lt_div_iff₀ hb).mp cost
  unfold d at h room
  linarith

variable [TopologicalSpace X] [ρ.IsOpenPosMeasure]

/-- Pass a scalar one-sided clock through a trace in measure. The
comparison is only required for sufficiently small starting times,
which may depend on the final time. -/
theorem TendstoInMeasure.lower_of_clock {u : ℝ → X → ℝ} {L : ℝ → ℝ}
    (tr : TendstoInMeasure ρ u (𝓝[>] 0) g) (cg : Continuous g)
    {t : ℝ} (ct : Continuous (u t)) (cl : ContinuousAt L t)
    (cmp : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, u s x + L (t - s) ≤ u t x) :
    ∀ x, g x + L t ≤ u t x := by
  obtain ⟨a, ha, lim⟩ := tr.exists_seq_tendsto_ae'
  have tend : Tendsto (fun i => t - a i) atTop (𝓝 t) := by
    simpa using (ha.mono_right nhdsWithin_le_nhds).const_sub t
  have ae : ∀ᵐ x ∂ρ, g x + L t ≤ u t x := by
    filter_upwards [lim] with x hx
    exact le_of_tendsto (hx.add (cl.tendsto.comp tend))
      ((ha.eventually cmp).mono fun i hi => hi x)
  have dense := Measure.dense_of_ae ae
  intro x
  exact closure_minimal (Subset.refl _) (isClosed_le (cg.add continuous_const) ct) (dense x)

end MeasureTheory
