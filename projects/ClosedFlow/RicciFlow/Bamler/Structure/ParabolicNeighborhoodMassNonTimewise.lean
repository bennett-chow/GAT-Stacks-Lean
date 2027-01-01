/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodMassEventual
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodMassAE
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # Whole-slice mass transfer without timewise convergence at the measured time

The original distinguished limit probability is retained. One subsequence from
the compactness paper supplies timewise convergence outside a single null set;
actual kernel time control then transfers the bound to the measured time.
The source estimates remain an explicit input of this general transfer engine.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- Source whole-slice bounds on an admitted future interval pass to the SAME
limit measure at its earlier time. No timewise convergence or common embedding
at that earlier time, and no almost-everywhere limit bound, is assumed. -/
theorem conjugate_measure_parabolicNeighborhood_slice_le_of_future_source_bounds
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) (hTimes : (P none).times.OrdConnected)
    {H : ℝ≥0} (hH : (P none).flow.IsHConcentrated H)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {A₀ A₁ A₂ m₀ m₁ m₂ p₀ p₁ p₂ : ℝ≥0}
    (hA₀ : A₀ < A₁) (hA₁ : A₁ < A₂) (hm₀ : m₀ ≤ m₁) (hm₁ : m₁ < m₂)
    (hp : p₁ < p₂)
    (hb₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hb₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hb₂ : ((x none).time : ℝ) - m₂ ∈ (P none).times)
    (s : (P none).times) (hs : ((x none).time : ℝ) - m₀ ≤ s)
    {b : ℝ} (hsb : (s : ℝ) < b) (hband : Ioo (s : ℝ) b ⊆ (P none).times)
    (hupper : b ≤ ((x none).time : ℝ) + p₁) {B : ℝ≥0∞}
    (hbound : ∀ t ∈ Ioo (s : ℝ) b, ∀ᶠ n in atTop,
      ∃ (ht : t ∈ (P (some n)).times)
        (hb : ((x (some n)).time : ℝ) - m₂ ∈ (P (some n)).times),
        ((P (some n)).conjugate.probability ⟨t, ht⟩ : Measure _) {y |
          (⟨⟨t, ht⟩, y⟩ : (P (some n)).flow.SpaceTime) ∈
            (P (some n)).flow.parabolicNeighborhood (x (some n)) A₂ m₂ p₂ hb} ≤ B) :
    ((P none).conjugate.probability s : Measure _) {y |
      (⟨s, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hb₀} ≤ B := by
  obtain ⟨κ, hκ, E, -, -, -, hnull, -, -, htimewise⟩ :=
    hconv.exists_subsequence_timewise hI
  apply (P none).conjugate.parabolicNeighborhood_slice_le_of_ae_future_bounds
    (P none).flow hH (x none) A₀ A₁ m₀ m₁ p₀ p₁ hA₀ hm₀ hb₀ hb₁ s hs hsb hband hupper
  have hgood : ∀ᵐ t ∂volume, t ∉ ⋂ N, E N := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hgood] with t ht htb
  have htlim := hband htb
  have hc := htimewise t ⟨(P none).subset htlim, ht⟩
  refine conjugate_measure_parabolicNeighborhood_slice_le_of_eventually_defined_le
    hc hI hTimes (fun o => x (o.map κ)) (hx.comp_strictMono hκ)
    htlim (Or.inr (mem_singleton t)) hA₁ hm₁ hp hb₁ hb₂ ?_
  exact hκ.tendsto_atTop.eventually (hbound t htb)

end RicciFlow.Bamler.Structure
