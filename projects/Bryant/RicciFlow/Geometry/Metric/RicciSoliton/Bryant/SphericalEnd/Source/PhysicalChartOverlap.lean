/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMovingChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartMovingTransitions

/-! # Physical overlap of varying-time charts over compact sets -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J)

/-- Along any convergent sequence in overlapping regular coordinates the true
physical finite-stage points eventually occur in both charts, at exactly the same
spatial points and times. The new coordinates converge to the prescribed ones. -/
theorem exists_physical_chart_overlap {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {p : K.lim.Carrier} {q : L.lim.Carrier}
    (hpq : K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (q, ⟨t, interior_subset hL⟩))
    {ps : ℕ → K.lim.Carrier} (hps : Tendsto ps atTop (𝓝 p)) :
    ∃ qs : ℕ → L.lim.Carrier, Tendsto qs atTop (𝓝 q) ∧
      ∀ᶠ n in atTop, B.chartPointAt L (κ n) (r (κ n)) (qs n) =
        B.chartPointAt K (κ n) (r (κ n)) (ps n) := by
  classical
  let P := B.subsequencePairs ρ
  let t₀ (n : ℕ) : physicalWindow (ρ (κ n)) :=
    ⟨0, ⟨neg_lt_zero.mpr (by positivity), le_rfl⟩⟩
  let z₀ (n : ℕ) : (P (some (κ n))).flow.SpaceTime :=
    ⟨t₀ n, (@nonempty_of_isProbabilityMeasure _ ((P (some (κ n))).flow.measurableSpace (t₀ n))
      _ ((P (some (κ n))).conjugate.probability (t₀ n)).property).some⟩
  let zs (n : ℕ) : (P (some (κ n))).flow.SpaceTime :=
    if h : r (κ n) ∈ (K.chart (κ n)).times then
      (K.chart (κ n)).toSpaceTime (K.toCarrier (κ n) (ps n), ⟨r (κ n), h⟩)
    else z₀ n
  have hrt := hr.comp hκ.tendsto_atTop
  have hg : ∀ᶠ n in atTop, r (κ n) ∈ (K.chart (κ n)).times ∧ r (κ n) ∈ K.lim.times := by
    filter_upwards [hκ.tendsto_atTop.eventually K.eventually_embedding,
      hrt.eventually (isOpen_interior.mem_nhds hK)] with n he hn
    exact ⟨he.1 (interior_subset hn), interior_subset hn⟩
  have hzt : (fun n => ((zs n).time : ℝ)) =ᶠ[atTop] fun n => r (κ n) := by
    filter_upwards [hg] with n hn
    simp only [zs, dite_eq_left hn.1, RegularChart.toSpaceTime_time]
  have hrep : ∀ᶠ n in atTop, ∃ h : ((zs n).time : ℝ) ∈ (K.chart (κ n)).times,
      ((zs n).time : ℝ) ∈ K.lim.times ∧ (K.chart (κ n)).toSpaceTime
      (K.toCarrier (κ n) (ps n), ⟨(zs n).time, h⟩) = zs n := by
    filter_upwards [hg] with n hn
    simp only [zs, dite_eq_left hn.1, RegularChart.toSpaceTime_time]
    exact ⟨hn.1, hn.2, trivial⟩
  obtain ⟨qs, hqs, he⟩ := K.exists_transition_at_moving_times L hκ
    (interior_subset hK) (interior_subset hL) p q hpq zs ps hps
    (hrt.congr' hzt.symm) hrep
  refine ⟨qs, hqs, ?_⟩
  filter_upwards [he, hg] with n hn hgood
  simp only [zs, dite_eq_left hgood.1, RegularChart.toSpaceTime_time] at hn
  obtain ⟨hl, _, heq⟩ := hn
  rw [B.chartPointAt_of_mem L _ hl, B.chartPointAt_of_mem K _ hgood.1]
  exact congrArg (fun z : (P (some (κ n))).flow.SpaceTime => z.point.val) heq

/-- Over a compact set on which the limit transition is defined, the physical
stage transition exists everywhere and its graph enters every open neighborhood
of the graph of the limiting transition. -/
theorem eventually_physical_chart_overlap_on_compact {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {T : Set K.lim.Carrier} (hT : IsCompact T)
    (τ : K.lim.Carrier → L.lim.Carrier)
    (hτ : ∀ p ∈ T, K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (τ p, ⟨t, interior_subset hL⟩))
    {W : Set (K.lim.Carrier × L.lim.Carrier)} (hW : IsOpen W)
    (hTW : ∀ p ∈ T, (p, τ p) ∈ W) :
    ∀ᶠ n in atTop, ∀ p ∈ T, ∃ q : L.lim.Carrier,
      (p, q) ∈ W ∧ B.chartPointAt L n (r n) q = B.chartPointAt K n (r n) p := by
  classical
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc K.lim.dim) K.lim.Carrier
  by_contra! hbad
  obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hbad
  choose ps hps hf using hs
  obtain ⟨p, hp, θ, hθ, hθp⟩ := hT.isSeqCompact hps
  obtain ⟨qs, hqs, hrep⟩ := B.exists_physical_chart_overlap K L hr hK hL (hσ.comp hθ)
    (hτ p hp) hθp
  have hh := (hθp.prodMk_nhds hqs).eventually (hW.mem_nhds (hTW p hp))
  obtain ⟨n, hn, he⟩ := (hh.and hrep).exists
  exact hf (θ n) (qs n) hn he

end BryantBlueprint.PhysicalSourceSlabs
