/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedEmbeddedKernelCompactMoments
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingTimePotentialMoments

import RicciFlow.VolumeDichotomy.ClosedLineQuantitativeNashTruncation

/-! # Removing a density cutoff on the original moving-pole chart tests

The normalized entropy cutoff is a continuous weighted density profile even
at a density zero. Its integrals use the original closed heat measures and
the physical limiting transition probability on the same compact chart image.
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

/-- For each cutoff height, a compact test on the specified comparison
maps recovers the truncated potential integrated against the actual kernel. -/
theorem original_physical_truncated_potential_on_prescribed_compacts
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
    (D : Set c.domain) (hD : IsCompact D) (δ : ℝ) :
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
    let cut (v : ℝ) := positiveSourceTimeTransition δ δ (Real.exp (-v)) * v
    IntegrableOn (fun y => cut (F y)) (e '' D) μ ∧
      Tendsto (fun i => ∫ y in c.embed i '' D, cut (pot i y) ∂ν i) atTop
        (𝓝 (∫ y in e '' D, cut (F y) ∂μ)) := by
  intro H T z pot ν R τ μ e A F cut
  let a (t : ℝ) := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t - s))
  let G (t z : ℝ) := -Real.log z - a t
  let W (p : ℝ × ℝ) := positiveSourceTimeTransition δ δ (Real.exp (a p.1) * p.2) *
    (Real.negMulLog p.2 - a p.1 * p.2)
  have prof := closedKernel_first_and_second_potential_profiles (Module.finrank ℝ E) s
  have joint (t y : ℝ) (ht : s < t) : ContinuousAt W (t, y) := by
    have ha : ContinuousAt (fun p : ℝ × ℝ => a p.1) (t, y) := by
      apply continuousAt_const.mul
      exact ContinuousAt.log (continuousAt_const.mul (continuous_fst.continuousAt.sub
        continuousAt_const)) (mul_pos (by positivity) (sub_pos.mpr ht)).ne'
    exact ((positiveSourceTimeTransition_contDiff δ δ).continuous.continuousAt.comp
      ((Real.continuous_exp.continuousAt.comp ha).mul continuous_snd.continuousAt)).mul
      (prof.1 t ht y).1
  have slices (t : ℝ) (ht : s < t) : Continuous (fun y => W (t, y)) :=
    continuous_iff_continuousAt.mpr fun y => (joint t y ht).comp
      (continuousAt_const.prodMk continuousAt_id)
  have law (t y : ℝ) (hy : 0 ≤ y) : W (t, y) = y * cut (G t y) := by
    have pw : Real.negMulLog y - a t * y = y * G t y := (prof.2.2 t y hy).1
    rcases hy.eq_or_lt with rfl | pos
    · simp [W, Real.negMulLog_def]
    have exp : Real.exp (-(G t y)) = Real.exp (a t) * y := by
      rw [show -(G t y) = a t + Real.log y by dsimp only [G]; ring, Real.exp_add, Real.exp_log pos]
    dsimp only [W, cut]
    rw [pw, exp]
    ring
  have hI := (P.original_strict_past_setting full hH).ordConnected_times none
  have hIl : ∀ t ∈ R.times, ∃ u ∈ R.times, u < t := by
    intro v hv
    exact ⟨v - 1, (P.originalOpenPairs_times full none).ge ((sub_lt_self v one_pos).trans hv.1),
      sub_lt_self v one_pos⟩
  have hopen : s ∈ K.lim.openTimes := ⟨interior_subset hs,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have physical := closedRegularChart_compact_open_kernel_observation hI hIl K.lim x hopen hst
    c.domain D hD (fun y => cut (G x.time y)) (fun y => W (x.time, y))
    (slices x.time hst) (law x.time)
  have conv := P.original_strict_past_kernel_observations_on_prescribed_comparison full hH σ hσ K
    θ hθ s hs w c hseq hem x xs J hx hst (fun t y => cut (G t y)) W
    (fun y => joint x.time y hst) slices (fun t _ => law t) D hD
  exact ⟨physical.1, physical.2.symm ▸ conv⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
