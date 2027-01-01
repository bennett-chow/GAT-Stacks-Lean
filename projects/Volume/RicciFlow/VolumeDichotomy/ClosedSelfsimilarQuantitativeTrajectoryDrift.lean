/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelfsimilarNashFloorOnAllCharts
import RicciFlow.VolumeDichotomy.ClosedUniformDriftOnSurvivingPhysicalTrajectories

/-! # Quantitative no-drift at the true pole potential of the actual trajectory -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- One constant works for every window, pair of charts, retained time pair and
surviving characteristic. Its only additional cost is the actual calibrated
potential of that later pole times the elapsed age divided by its physical age. -/
theorem original_quantitative_first_moment_on_physical_trajectories
    (dim : 2 ≤ Module.finrank ℝ E) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a b : ℝ} (_ : b ≤ 0)
      (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
      (σ : ℕ → ℕ) (_ : StrictMono σ),
      let S (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
      let maps := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)
      let n := (Module.finrank ℝ E : ℝ)
      let hI : (S none).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
      let v := nonterminalDensity hI (S none).conjugate
      ∃ bad : Set ℝ, volume bad = 0 ∧ ∀ {ι : Type*} (K : ι → ConvergenceChart S maps ∅)
        (i j : ι), (∀ k, HeatKernelPairTendsto (K i) (K k)) →
        TimewiseTendsto (K i) → TimewiseTendsto (K j) →
        ∀ (x : (K i).lim.Carrier) (y : (K j).lim.Carrier) (s t : ℝ)
        (st : s < t) (ht : t ∈ interior (K i).lim.times) (hs : s ∈ interior (K j).lim.times),
        s ∉ bad → t ∉ bad →
        ∀ c : ℝ → (S none).flow.regularPart,
        (c t).val = (K i).lim.toSpaceTime (x,⟨t,interior_subset ht⟩) →
        (c s).val = (K j).lim.toSpaceTime (y,⟨s,interior_subset hs⟩) →
        (∀ q ∈ Icc s t, P.HasPhysicalCharacteristicAt htimes σ W c q) →
        (∀ q ∈ Icc s t, ∃ k, ∃ z : (K k).lim.Carrier, ∃ hq : q ∈ interior (K k).lim.times,
          (c q).val = (K k).lim.toSpaceTime (z,⟨q,interior_subset hq⟩)) →
        let f := -Real.log (v (c t).val) - n / 2 * Real.log (4 * Real.pi * (0 - t)) - W
        (∫⁻ z, edist ((K j).lim.slice ⟨s,interior_subset hs⟩ y) z
          ∂(S none).flow.kernel _ _ st.le ((K i).lim.slice ⟨t,interior_subset ht⟩ x)) ≤
            ENNReal.ofReal (Real.sqrt (64 * (B + max 0 (f / (0-t) * (t-s) / 3))) *
              Real.sqrt (t-s)) := by
  let n := (Module.finrank ℝ E : ℝ)
  let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n / 2)
  obtain ⟨Y,_,entropy⟩ := P.original_one_nash_budget_on_all_window_charts dim hε good
  let B := max 0 (Real.log Z + 1 + Y + n/2 + n * Real.log (4*Real.pi))
  refine ⟨B,le_max_left _ _,?_⟩
  intro a b hb htimes σ hσ S maps n' hI v
  obtain ⟨bad,null,mom⟩ := P.limit_moment_on_good_time_pairs_of_ordinary_kernel_lower
    dim complete sep hb htimes σ hσ
  refine ⟨bad,null,?_⟩
  intro ι K i j pairs first second x y s t st ht hs sg tg c pole early path cover f
  have dur := sub_pos.mpr st
  have neg : t < 0 := ((htimes none).le ((K i).lim.times_subset (interior_subset ht))).2.trans_le hb
  let cost := f / (0-t) * (t-s) / 3
  have raw := P.ordinary_kernel_lower_on_chart_changing_characteristic conc hε good hb htimes
    σ hσ W anchor K i pairs x ht dur c pole (by simpa only [sub_sub_cancel] using path)
    (by simpa only [sub_sub_cancel] using cover)
  rw [sub_sub_cancel] at raw
  change Real.exp (-cost - n / 2 * Real.log (4 * Real.pi * (t-s))) ≤
    (S none).flow.regularPartHeatKernel (c t).val (c s).val at raw
  rw [pole,early] at raw
  have floors := entropy (t-s) hb htimes σ hσ (K i) x t ht neg
  have estimate := mom (K i) (K j) first second (pairs j) x y st (interior_subset ht) hs
    sg tg cost Y raw (by
      filter_upwards [floors] with k row hk
      simpa only [sub_sub_cancel] using row hk (t-s) ⟨dur,le_rfl⟩)
  apply estimate.trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · have constant : Real.log Z + 1 + Y + n/2 + n * Real.log (4*Real.pi) ≤ B := le_max_right _ _
    have hh := add_le_add constant (le_max_right 0 cost)
    change Real.log Z + (cost+1) + Y + n/2 + n * Real.log (4*Real.pi) ≤ B + max 0 cost
    linarith only [hh]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
