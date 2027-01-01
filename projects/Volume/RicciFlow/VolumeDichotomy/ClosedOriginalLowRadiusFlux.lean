/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalLowRadiusSliceVolume
import RicciFlow.VolumeDichotomy.ClosedRegularFluxOnPackingShell

/-! # Ordinary shell flux at the actual original small-radius locus -/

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

/-- On each admissible time slice, an ordinary flux supported on smooth points
with low original radius has integral of order square root of the observation scale.
The two constants are uniform in the time slice, scale, and choice of flux. -/
theorem original_window_flux_of_small_row_limsup
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩) (s : Iio h) (A : ℝ≥0) :
    let past (z : (rows none).flow.SpaceTime) : (closedLimitStrictPast Q full).SpaceTime :=
      ⟨⟨z.time, z.time.2.1.2.2⟩, z.point⟩
    ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ (t : Ioo a h), a ≤ (t : ℝ) - 19 * (r : ℝ) ^ 2 →
      ∀ (g : SliceManifold (rows none).flow t 4 → ℝ), Continuous g → ∀ D : ℝ, 0 ≤ D →
      (∀ x ∈ Function.support g, |g x| ≤ D / (r : ℝ)) →
      (∀ x ∈ Function.support g,
        (SliceManifold.val x).val ∈ smoothSet corr ∅ hord hNon hCompat ∧
        past (SliceManifold.val x).val ∈ closedPastPoleCoverWindow Q full p s A ∧
        ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
          y none = closedPastOriginalPoint Q full (past (SliceManifold.val x).val) ∧
          P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
          limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
      letI := SliceManifold.sigmaCompactSpace (F := (rows none).flow) (t := (t : ℝ)) (n := 4)
        (hord none) (hNon none)
      let μ := riemannianVolumeMeasure (𝓡 4) (SliceManifold (rows none).flow t 4)
        (SliceManifold.metric (rows none).flow t 4)
      Integrable g μ ∧ |∫ x, g x ∂μ| ≤ (D * B) * Real.sqrt r := by
  intro past
  obtain ⟨B, hB, c, hc, volume⟩ := P.original_window_slice_volume_of_small_row_limsup
    hab hS htimes hdim full hpole hH h17 hthree p s A
  refine ⟨B, hB, c, hc, ?_⟩
  intro r hr small t margin g cont D hD bound support
  let S := SliceManifold.val '' Function.support g
  have hvol := volume r hr small t margin S
    (by rintro z ⟨x, hx, rfl⟩ _; exact (support x hx).1)
    (by rintro z ⟨x, hx, rfl⟩ _; exact (support x hx).2.1)
    (by rintro z ⟨x, hx, rfl⟩ _; exact (support x hx).2.2)
  have pos : 0 < (r : ℝ) := hr
  obtain ⟨hi, cost⟩ := closedRegularSlice_continuous_flux_le_packing
    (hord none) (hNon none) (hCompat none) g cont (S := S) subset_rfl
    (div_nonneg hD pos.le) (mul_nonneg (mul_nonneg hB.le pos.le) (Real.sqrt_nonneg _)) bound hvol
  refine ⟨hi, cost.trans_eq ?_⟩
  field_simp [pos.ne']

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
