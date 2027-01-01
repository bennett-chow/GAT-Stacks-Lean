/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEmbeddedKernelCompactMoments
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingTimePotentialMoments

/-! # Local potential moments against the actual limiting transition measure -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- Both compact potential moments converge against the physical transition row.
The signed and squared limiting observables are integrable on the entire compact
image even when the limiting kernel has zeros. -/
theorem original_physical_potential_moments_on_prescribed_compacts
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (s : ℝ) (hs : s ∈ interior K.lim.times)
    (w : K.lim.Carrier)
    (c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s) (P.sliceKernel s)
      (fun B =>
        let τ : (physicalRows[P,σ] none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
        let μ : Measure ((physicalRows[P,σ] none).flow.Slice τ) :=
          (physicalRows[P,σ] none).conjugate.probability τ
        μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)))
    (hseq : c.seq = σ ∘ θ)
    (hem : ∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
      c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val)
    (x : (physicalRows[P,σ] none).flow.SpaceTime)
    (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ)
    (hx : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).time)
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).point) J)
    (hst : s < (x.time : ℝ))
    (D : Set c.domain) (hD : IsCompact D) :
    let H (i : ℕ) : KernelFunction N := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let T (i : ℕ) : ℝ := (xs (θ i)).time
    let z (i : ℕ) : N := (xs (θ i)).point.val
    let pot (i : ℕ) : N → ℝ :=
      kernelPotential (P.metric (c.seq i)) (H (c.seq i)) s (T i) (z i)
    let ν (i : ℕ) : Measure N :=
      conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i)) (T i) (z i) s
    let R := physicalRows[P,σ] none
    let τ : R.times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
    let μ := R.flow.kernel τ x.time hst.le x.point
    let e := K.lim.slice ⟨s, interior_subset hs⟩ ∘ (Subtype.val : c.domain → K.lim.Carrier)
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - s))
    let F (y : R.flow.Slice τ) := -Real.log (R.flow.regularPartHeatKernel x ⟨τ, y⟩) - A
    IntegrableOn F (e '' D) μ ∧ IntegrableOn (fun y => F y ^ 2) (e '' D) μ ∧
      Tendsto (fun i => ∫ y in c.embed i '' D, pot i y ∂ν i) atTop (𝓝 (∫ y in e '' D, F y ∂μ)) ∧
      Tendsto (fun i => ∫ y in c.embed i '' D, pot i y ^ 2 ∂ν i) atTop
        (𝓝 (∫ y in e '' D, F y ^ 2 ∂μ)) := by
  intro H T z pot ν R τ μ e A F
  let t := (x.time : ℝ)
  let G (y : ℝ) := -Real.log y - A
  let g₁ (y : ℝ) := Real.negMulLog y - A * y
  let g₂ (y : ℝ) := (-2 * (Real.sqrt y * Real.log (Real.sqrt y)) - A * Real.sqrt y) ^ 2
  have hI := (P.original_strict_past_setting full hH).ordConnected_times none
  have hIl : ∀ t ∈ R.times, ∃ u ∈ R.times, u < t := by
    intro v hv
    exact ⟨v - 1, (P.originalOpenPairs_times full none).ge ((sub_lt_self v one_pos).trans hv.1),
      sub_lt_self v one_pos⟩
  have hopen : s ∈ K.lim.openTimes := ⟨interior_subset hs,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have profiles := closedKernel_first_and_second_potential_profiles (Module.finrank ℝ E) s
  have first := closedRegularChart_compact_open_kernel_observation hI hIl K.lim x hopen hst
    c.domain D hD G g₁ (profiles.2.1 t).1 (fun y hy => (profiles.2.2 t y hy).1)
  have second := closedRegularChart_compact_open_kernel_observation hI hIl K.lim x hopen hst
    c.domain D hD (fun y => G y ^ 2) g₂ (profiles.2.1 t).2 (fun y hy => (profiles.2.2 t y hy).2)
  have moments := P.original_strict_past_moving_pole_potential_moments full hH σ hσ K θ hθ s hs
    w c hseq hem x xs J hx hst D hD
  exact ⟨first.1, second.1, first.2.symm ▸ moments.1, second.2.symm ▸ moments.2⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
