/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactNash
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleMass
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelBandVariance
import RicciFlow.VolumeDichotomy.ClosedPotentialSquareFromCompactMass

/-! # Global square moment of a moving pole potential from one regular chart

The mass of a single compact comparison set need only have a positive limit.
Its signed potential integral controls the full mean by the closed-flow
variance estimate, hence bounds the entire second moment on the original rows.
-/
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

/-- A compact test of positive limiting *moving-kernel* mass on the named
comparison controls the global second moment of the closed kernel potential.
The pole times eventually agree with the indicated time. -/
theorem original_strict_past_potential_square_bound_of_positive_compact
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
    (htime : ∀ᶠ i in atTop, ((xs (θ i)).time : ℝ) = x.time)
    (D : Set c.domain) (hD : IsCompact D)
    (hpos : 0 < ((physicalRows[P,σ] none).flow.kernel
      ⟨s, K.lim.times_subset (interior_subset hs)⟩ x.time hst.le x.point).real
      (K.lim.slice ⟨s, interior_subset hs⟩ '' (Subtype.val '' D))) :
    let H (i : ℕ) : KernelFunction N := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    ∃ B : ℝ, ∀ᶠ i in atTop,
      (∫ y, (kernelPotential (P.metric (c.seq i)) (H (c.seq i)) s x.time
        (xs (θ i)).point.val y) ^ 2 ∂conjugateKernelMeasure (P.metric (c.seq i))
          (H (c.seq i)) x.time (xs (θ i)).point.val s) ≤ B := by
  intro H
  let R := physicalRows[P,σ]
  let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
  let m i := conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i)) x.time (xs (θ i)).point.val s
  let f i := kernelPotential (P.metric (c.seq i)) (H (c.seq i)) s x.time (xs (θ i)).point.val
  let U i := c.embed i '' D
  let q i := (m i).real (U i)
  let j i := ∫ y in U i, f i y ∂m i
  let q₀ := ((R none).flow.kernel τ x.time hst.le x.point).real
    (K.lim.slice ⟨s, interior_subset hs⟩ '' (Subtype.val '' D))
  have mass : Tendsto q atTop (𝓝 q₀) := by
    apply (P.original_strict_past_moving_kernel_mass_on_prescribed_comparison full hH σ hσ K θ hθ
      s hs w c hseq hem x xs J hx hst D hD).congr'
    filter_upwards [htime] with i hi
    simp only [q, m, U, H, hi]
  obtain ⟨j₀, signed⟩ : ∃ j₀ : ℝ, Tendsto j atTop (𝓝 j₀) :=
    ⟨_, P.original_strict_past_nash_potential_on_prescribed_comparison full hH σ hσ K θ hθ
      s hs w c hseq hem x xs J hx hst htime D hD⟩
  have hth : (x.time : ℝ) ≤ h := x.time.property.1.le
  have var := c.strict.tendsto_atTop.eventually
    (P.original_band_kernel_potential_variance (hst.trans_le hth))
  let : BorelSpace N := borelSpace_borelOf N
  have meas (i : ℕ) : MeasurableSet (U i) :=
    (hD.image (c.localDiffeo i).contMDiff.continuous).measurableSet
  exact potential_square_bounded_of_compact_observations m f U meas hpos
    (var.mono fun i hi => hi s x.time le_rfl hst hth (xs (θ i)).point.val) mass signed


end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
