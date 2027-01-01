/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceCover
import RicciFlow.Bamler.MetricFlow.TerminalPointConvergence
/-! # Localized covers from actual terminal-kernel convergence
The original full-flow correspondence retains every source point. Compact kernel
convergence derives convergence of the distinguished poles; real cover budgets
are passed to the limit without rounding the conclusion.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal NNReal
universe u v
namespace Bamler.MetricFlow.Correspondence
section RealBudget
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}
private theorem localized_real_budget
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    (x : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hfixed : ∀ n, ((x (some n)).time : ℝ) = (x none).time)
    (htop : ∀ n, IsGreatest (I (some n)) ((x (some n)).time : ℝ))
    {A₀ A₁ m₀ m₁ r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ I none)
    (S : ∀ o, Set (F o).SpaceTime) (N : ℝ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
              z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (F none).SpaceTime,
      (c : Set _) ⊆ S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S none ∩
        (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp := by
  have hN : 0 ≤ N := by
    obtain ⟨_, c, hc, _⟩ := hcover.exists
    exact (Nat.cast_nonneg c.card).trans hc
  obtain ⟨c, hcS, hcN, hc⟩ :=
    C.exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers
      hC hTimes hadmit x hx hfixed htop hA hm hr hbase₀ hbase₁ hdeep S ⌊N⌋₊ happrox
      (hcover.mono fun _ ⟨c, hcN, hc⟩ => ⟨c, Nat.le_floor hcN, hc⟩)
  exact ⟨c, hcS, (Nat.cast_le.mpr hcN).trans (Nat.floor_le hN), hc⟩
end RealBudget

/-- Pass full-source localized finite covers to the limit from actual kernel convergence. -/
theorem exists_finset_localized_cover_of_terminal_kernel_convergence
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    (C : Correspondence.{u, v} F (I none)) {T : ℝ}
    (hT : ∀ o, IsGreatest (I o) T) (p : ∀ o, (F o).Slice ⟨T, (hT o).1⟩)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ k in atTop, Icc a b ⊆ I (some k))
    (hdist : ∀ a b, Icc a b ⊆ I none →
      Tendsto (fun k => (C.restrictTime
        (inter_subset_left : I none ∩ Icc a b ⊆ I none)).fDistanceWithin (some k) none
          ((F (some k)).conjugateHeatKernelOfGreatest (hT (some k)) (p (some k)))
          ((F none).conjugateHeatKernelOfGreatest (hT none) (p none)) ∅) atTop (𝓝 0)) :
    let x : ∀ o, (F o).SpaceTime := fun o => ⟨⟨T, (hT o).1⟩, p o⟩
    ∀ {A₀ A₁ m₀ m₁ r : ℝ≥0} (_hA : A₀ < A₁) (_hm : m₀ < m₁) (_hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (_hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (_hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ I none)
    (S : ∀ o, Set (F o).SpaceTime) (N : ℝ)
    (_happrox : ∀ z ∈ S none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (_hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
              z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp),
    ∃ c : Finset (F none).SpaceTime,
      (c : Set _) ⊆ S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ S none ∩
        (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp := by
  intro x A₀ A₁ m₀ m₁ r hA hm hr hbase₀ hbase₁ hdeep S N happrox hcover
  have hconv : ConjugateFlowConvergesWithinOnCompacts C I (fun _ => subset_rfl)
      (fullConjugate fun o => (F o).conjugateHeatKernelOfGreatest (hT o) (p o)) ∅ := by
    intro a b hab
    rw [empty_inter]
    exact conjugateFlowConvergesWithin_of_tendsto
      (C.restrictTime (inter_subset_left : I none ∩ Icc a b ⊆ I none))
      (fun o => (F o).conjugateHeatKernelOfGreatest (hT o) (p o)) (hdist a b hab)
  have hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ :=
    C.pointConvergesWithin_of_terminalKernel_converges hT p hconv
  exact localized_real_budget
    (fun _ _ hab => by rw [sdiff_eq_empty.mpr hab, measure_empty]) hTimes hadmit
    x hx (fun _ => rfl) (fun k => hT (some k))
    hA hm hr hbase₀ hbase₁ hdeep S N happrox hcover
end Bamler.MetricFlow.Correspondence
