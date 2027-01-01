/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusSliceVolume
import RicciFlow.VolumeDichotomy.ClosedCountedSliceNashVariation

/-! # Endpoint equality on earlier-time bands of the original closed presentation -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
open RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  {a : ℝ} (hab : a < h)
  (hS : Setting (restrictFamily P.poleRows (Ioo a h))
    (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a h)) ∅
    (bamlerHn (Module.finrank ℝ E)))
  (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a h) o).times = Ioo a h)
local notation "rows" => restrictFamily P.poleRows (Ioo a h)
local notation "corr" => restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a h)
local notation "hord" => hS.ordConnected_times
local notation "hNon" => (fun o => Set.Nontrivial.mono
  (Set.Infinite.nontrivial (Ioo_infinite hab))
  (le_of_eq (Eq.symm (htimes o))))
local notation "hCompat" => hS.regularPartsCompatible'
local notation "reg" => regularSpacetime (P := rows) hord hNon hCompat

/-- On a compact interior time band, the original closed-row packing theorem
absorbs the inverse-radius derivative cost. The sole geometric support condition
concerns the part of the specified shells lying on the observed slice. -/
theorem original_band_endpoint_equality_from_low_radius_shells
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let past (z : (rows none).flow.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time, z.time.2.1.2.2⟩, z.point⟩
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (α β u v : ℝ), a < α → β < h → u ≤ v →
      ∀ (r : ℕ → ℝ≥0), (∀ k, 0 < r k) → Tendsto (fun k => (r k : ℝ)) atTop (𝓝 0) →
      ∀ (F : ℕ → ℝ → ℝ → ℝ) (shell : ℕ → ℝ → ℝ → Set (rows none).flow.regularPart)
        (D X Y : ℝ), 0 ≤ D →
      (∀ k, IntegrableOn (fun t => F k t u) (Icc α β) ∧
        IntegrableOn (fun t => F k t v) (Icc α β)) →
      (∀ᶠ k in atTop, ∀ᵐ t ∂volume.restrict (Icc α β), ∀ q ∈ Icc u v,
        ∀ z ∈ shell k t q, (reg none).time z = t →
          z.val ∈ smoothSet corr ∅ hord hNon hCompat ∧
          past z.val ∈ closedPastPoleCoverWindow Q full p s A ∧
          ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
            y none = closedPastOriginalPoint Q full (past z.val) ∧
            P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
            limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r k : ℝ≥0)) →
      (∀ᶠ k in atTop, ∀ᵐ t ∂volume.restrict (Icc α β), ∀ q ∈ Icc u v,
        ∃ d : ℝ, HasDerivAt (F k t) d q ∧
          ‖d‖ₑ ≤ ENNReal.ofReal (D / (r k : ℝ)) * (reg none).sliceVolume t (shell k t q)) →
      Tendsto (fun k => ∫ t in Icc α β, F k t u) atTop (𝓝 X) →
      Tendsto (fun k => ∫ t in Icc α β, F k t v) atTop (𝓝 Y) → X = Y := by
  intro past
  obtain ⟨B, hB, c, hc, bounds⟩ := P.original_window_slice_volume_of_small_row_limsup
    hab hS htimes hdim full hpole hH h17 hthree p s A
  refine ⟨c, hc, ?_⟩
  intro α β u v interiorL interiorR ordered r positive vanish F shell D X Y hD ends active flux
    left right
  apply closedLine_band_entropy_equal_of_counted_slices ordered F (fun k => (r k : ℝ))
    (fun k => positive k) vanish (fun k t q => (reg none).sliceVolume t (shell k t q))
    hD hB.le ends _ flux left right
  have margin : Tendsto (fun k => 19 * ((r k : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa using (vanish.pow 2).const_mul 19
  filter_upwards [active, margin.eventually (Iio_mem_nhds (sub_pos.mpr interiorL)),
    vanish.eventually (Iio_mem_nhds zero_lt_one)] with k hs hm small
  filter_upwards [hs, ae_restrict_mem measurableSet_Icc] with t hs band q hq
  have ht : t ∈ Ioo a h := ⟨interiorL.trans_le band.1, band.2.trans_lt interiorR⟩
  have back : a ≤ t - 19 * (r k : ℝ) ^ 2 := by
    change 19 * (r k : ℝ) ^ 2 < α - a at hm
    linarith [band.1]
  exact bounds (r k) (positive k) small ⟨t, ht⟩ back (shell k t q)
    (fun z hz eq => (hs q hq z hz eq).1)
    (fun z hz eq => (hs q hq z hz eq).2.1)
    (fun z hz eq => (hs q hq z hz eq).2.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
