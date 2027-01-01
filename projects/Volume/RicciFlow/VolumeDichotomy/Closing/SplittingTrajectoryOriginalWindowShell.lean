/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryShellCover
import RicciFlow.VolumeDichotomy.ClosedOriginalLimitWindowVolume

/-! # Shell volume on the literal original closed-flow comparison window

The finite geometric cover is explicit. Its fourth-power bounds are supplied
by the proved original-window theorem, on ONE family/correspondence/Setting.
All enlarged backward bases remain in that same open window. No replacement
kernel, smooth locus or packing-content subadditivity is assumed.

This leaf is checked against the exact frozen OriginalRadius providers;
its compatibility differences from J remain separately inventoried.
-/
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
  {a b : ℝ} (hab : a < b) (hbh : b ≤ h)
  (hS : Setting (restrictFamily P.poleRows (Ioo a b))
    (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅
    (bamlerHn (Module.finrank ℝ E)))
  (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)

local notation "rows" => restrictFamily P.poleRows (Ioo a b)
local notation "corr" => restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)
local notation "hord" => hS.ordConnected_times
local notation "hnon" => (fun o => Set.Nontrivial.mono
  (Set.Infinite.nontrivial (Ioo_infinite hab))
  (le_of_eq (Eq.symm (htimes o))))
local notation "hcompat" => hS.regularPartsCompatible'
local notation "reg" => regularSpacetime (P := rows) hord hnon hcompat

include hbh

/-- A finite radius-r geometric cover on the actual original window gives
actual chart shell volume O(r^(2-ε)). The counting input remains explicit. -/
theorem original_window_chart_shell_volume_le_of_finite_cover
    (hdim : Module.finrank ℝ E = 4)
    (t : Ioo a b) {r : ℝ≥0} (hr : 0 < r) {ι : Type v} [Fintype ι]
    (q : ι → (rows none).flow.SpaceTime)
    (hb₀ : ∀ j, ((q j).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (rows none).times)
    (hb₁ : ∀ j, ((q j).time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ (rows none).times)
    {φ : SpacetimeChart (rows none).times (rows none).flow.regularPart (reg none).time}
    (hφ : φ ∈ (reg none).atlas) (ht : (t : ℝ) ∈ φ.times)
    (U : Set φ.Carrier) (W : ι → Set φ.Carrier) (hW : ∀ j, IsOpen (W j))
    (hcover : U ⊆ ⋃ j, W j)
    (hsm : ∀ j, ∀ z ∈ (reg none).chartSliceImage φ t (W j),
      (reg none).time z = t → z.val ∈ smoothSet corr ∅ hord hnon hcompat)
    (hmem : ∀ j, (reg none).chartSliceImage φ t (W j) ⊆
      ((↑) : (rows none).flow.regularPart → (rows none).flow.SpaceTime) ⁻¹'
        (rows none).flow.parabolicNeighborhood (q j) r (r ^ 2) (r ^ 2) (hb₀ j))
    {A ε : ℝ} (hA : 0 ≤ A)
    (hcard : (Fintype.card ι : ℝ) ≤ A * (r : ℝ) ^ (-2 - ε)) :
    (riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)).real U ≤
      16 * closedPastCoarseVolumeConstant * A * (r : ℝ) ^ (2 - ε) ∧
      riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) U < ⊤ := by
  have hrreal : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD := closedPastCoarseVolumeConstant_pos
  have hvol (j : ι) : (reg none).sliceVolume t
      ((reg none).chartSliceImage φ t (W j)) ≤
      ENNReal.ofReal (closedPastCoarseVolumeConstant * (2 * (r : ℝ)) ^ 4) := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      P.original_window_smooth_sliceVolume_le hdim hab hbh hS htimes (q j) t hr
        (hb₀ j) (hb₁ j) ((reg none).chartSliceImage φ t (W j)) (hsm j) (hmem j)
  have hbound := splittingTrajectory_chart_shell_volume_le (reg none) hφ ht U W hW hcover
    (fun j => (reg none).chartSliceImage φ t (W j)) (fun _ => subset_rfl)
    closedPastCoarseVolumeConstant_pos.le hrreal hvol hcard
  have hn : 0 ≤ 16 * closedPastCoarseVolumeConstant * A * (r : ℝ) ^ (2 - ε) := by
    positivity
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal hn] at hreal
  exact ⟨hreal, hbound.trans_lt ENNReal.ofReal_lt_top⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
