/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite

/-! # Eventual finite P-star localization from actual point convergence -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow.Correspondence
open Filter
open scoped Topology
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}

/-- An admitted fixed backward window containing the limit point has an eventual
source P-star bound with zero forward extent and one finite spatial radius. -/
theorem exists_eventually_mem_parabolicNeighborhood_of_pointConverges
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected) {H : ℝ≥0} (hH : (F none).IsHConcentrated H)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    (m : ℝ≥0) (hbase : ((x none).time : ℝ) - m ∈ I none)
    (hlower : ((x none).time : ℝ) - m < (y none).time)
    (hsourceBase : ∀ᶠ k in atTop, ((x (some k)).time : ℝ) - m ∈ I (some k))
    (hupper : ∀ᶠ k in atTop, ((y (some k)).time : ℝ) ≤ (x (some k)).time) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ᶠ k in atTop,
      ∃ hb : ((x (some k)).time : ℝ) - m ∈ I (some k),
        y (some k) ∈ (F (some k)).parabolicNeighborhood (x (some k)) R m 0 hb := by
  have hlimupper : ((y none).time : ℝ) ≤ (x none).time :=
    le_of_tendsto_of_tendsto hy.1 hx.1 hupper
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hlower
  have hbT : b < ((x none).time : ℝ) := hb₂.trans_le hlimupper
  let m₀ : ℝ≥0 := ⟨((x none).time : ℝ) - b, (sub_pos.mpr hbT).le⟩
  have hbaseeq : ((x none).time : ℝ) - m₀ = b := sub_sub_cancel _ _
  have hm : m₀ < m := by change ((x none).time : ℝ) - b < m; linarith only [hb₁]
  have hbmem : ((x none).time : ℝ) - m₀ ∈ I none := by
    rw [hbaseeq]
    exact hTimes.out hbase (x none).time.2 ⟨hb₁.le, hbT.le⟩
  have hby : (⟨((x none).time : ℝ) - m₀, hbmem⟩ : I none) ≤ (y none).time := by
    change ((x none).time : ℝ) - m₀ ≤ (y none).time
    rw [hbaseeq]
    exact hb₂.le
  have hfinite := (F none).kernelProbability_wassersteinOnePrimal_ne_top hH
    ⟨((x none).time : ℝ) - m₀, hbmem⟩ (x none).time (y none).time
    (sub_le_self _ m₀.coe_nonneg) hby (x none).point (y none).point
  obtain ⟨R₀, hcost, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr hfinite)
  have hmem : y none ∈ (F none).parabolicNeighborhood (x none) R₀ m₀ 0 hbmem :=
    ⟨hby, by simpa using hlimupper, hcost⟩
  refine ⟨R₀ + 1, by positivity, ?_⟩
  exact eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    hC hTimes x y hx hy (show R₀ < R₀ + 1 by simp) hm hbmem hbase hsourceBase
    (by simpa using hupper) hmem
end Bamler.MetricFlow.Correspondence
