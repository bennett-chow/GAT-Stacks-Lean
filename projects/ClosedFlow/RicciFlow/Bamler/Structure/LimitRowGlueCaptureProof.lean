/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowTiedCompactnessChildren
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailParent

/-! # (G′-conv): capture by the glued maps, over the chart capture

Bamler II, arXiv:2008.09298v2, `Thm_smooth_convergence` (Theorem 9.31(c), direction "only
if", at varying times).

`limitRowGlueCapture_of_chartCapture` proves the frozen child (G′-conv)
`LimitRowGlueCaptureStatement` (`LimitRowWindowTiedCompactnessChildren.lean`) over one named
child, `LimitRowGlueChartCaptureStatement`: row points converging within `C` to `z ∈ ℛ*` are,
for every neighbourhood `V` of the chart coordinate `q₀` of `z`, eventually images
`Dg.map (κ m) c(q', s m)` with `q' ∈ V`. The sequence `x'ₘ = c(q'ₘ, sₘ) → z` is then extracted
by `exists_seq_tendsto_of_forall_nhds_eventually` (chart carriers are second countable).

The child is the last clause of Lane B's `limitRowSliceChartCaptureAtRegular`
(`LimitRowSliceChartCaptureAtRegular.lean`, not tracked at the time of writing), with
`z ∈ ℛ*` in place of `z ∈ ℛ` and `t(z) ∈ (w, 0)` (`ℛ* ⊆ ℛ` is `Dg.star_subset_regular`, and
`t(z) ∈ (w, 0)` is the first clause of `z ∈ ℛ*`); `LimitRowPointsConvergeWithin` and
`CentredLimitPointsConverge` have the same body.

*Top-time check.* Points of `ℛ*` have times in the open window `(w, 0)`, interior to
`R.times = (-∞, 0]`, so the chart time `t(z)` can be chosen interior to the chart times; the
failure of capture at a chart's top time does not arise.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child of (G′-conv): chart capture at a point of `ℛ*`** (Bamler II Theorem 9.31(c), "only
if", at varying times). For glued maps `Dg` along the whole sequence on the window `(w, 0)`,
`z ∈ ℛ*` and row points `p m` of `Z (φ (κ m))` converging within `C` along `κ` at times `s m` to
`z`, there is a regular chart `c` with `z = c(q₀, t(z))`, `t(z)` interior to the chart times,
such that for every neighbourhood `V` of `q₀`, eventually `p m = Dg.map (κ m) c(q', s m)` for
some `q' ∈ V`.

*Why true.* This is the last clause of `limitRowSliceChartCaptureAtRegular` (Lane B, proved
with no children in the untracked `LimitRowSliceChartCaptureAtRegular.lean`): the chart piece
`limitRow_regularChartPiece` about `z`, floors at `Dg.map k θ` on the piece (`radius_lower`,
`density_lower`), `Dg.point_tendsto` at spread times, `limitRowSpacetimeMapsSliceCaptureVarying`
and `limitRowFloorPointsCloseVarying` for `d(p m, Dg.map (κ m) z) → 0`, then the varying capture
again. Size: about 170 lines (as written by Lane B).

*Refute note.* Not vacuous: static flat rows with `Dg` the identity coordinates. `z ∈ ℛ*` forces
`t(z) ∈ (w, 0)`, an interior time of `R`, so the chart-top-time failure does not apply. -/
def LimitRowGlueChartCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (w : ℝ) (M : ℕ),
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id),
    ∀ z ∈ limitRowStar Z φ R C M w hI hIn hcompat, ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M), CentredLimitPointsConverge C κ s p z →
    ∃ (c : R.flow.RegularChart) (q₀ : c.Carrier) (ht₀ : (z.time : ℝ) ∈ interior c.times),
      z = c.toSpaceTime (q₀, ⟨z.time, interior_subset ht₀⟩) ∧
      ∀ V ∈ 𝓝 q₀, ∀ᶠ m in atTop, ∃ q' ∈ V, ∃ hτ : s m ∈ c.times,
        p m = Dg.map (κ m) (c.toSpaceTime (q', ⟨s m, hτ⟩))

/-- **(G′-conv) over the chart capture.** See the module docstring. -/
theorem limitRowGlueCapture_of_chartCapture (hcc : LimitRowGlueChartCaptureStatement.{u} E) :
    LimitRowGlueCaptureStatement.{u} E := by
  classical
  intro _ Y Z htol φ R C hZ a M _ha _hlt hS hI hIn hcompat Dg σ hσ x hx s hs xs hconv
  obtain ⟨c, q₀, ht₀, hxc, hV⟩ :=
    hcc Y Z htol φ R C hZ a M hS hI hIn hcompat Dg x hx σ hσ s xs hconv
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨zs, hzs, hP⟩ := exists_seq_tendsto_of_forall_nhds_eventually
    (P := fun m q' => ∃ hτ : s m ∈ c.times,
      xs m = Dg.map (σ m) (c.toSpaceTime (q', ⟨s m, hτ⟩))) hV
  have hsc : ∀ᶠ m in atTop, s m ∈ c.times :=
    hs.eventually (mem_interior_iff_mem_nhds.1 ht₀)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℕ → c.times, ∀ m, τ m = if h : s m ∈ c.times then ⟨s m, h⟩
      else ⟨x.time, interior_subset ht₀⟩ := ⟨_, fun _ => rfl⟩
  have hτ : Tendsto τ atTop (𝓝 ⟨x.time, interior_subset ht₀⟩) := by
    rw [tendsto_subtype_rng]
    refine hs.congr' ?_
    filter_upwards [hsc] with m hm
    rw [hτdef, dite_eq_left hm]
  have hlim : Tendsto (fun m => c.toSpaceTime (zs m, τ m)) atTop
      (𝓝 (c.toSpaceTime (q₀, ⟨x.time, interior_subset ht₀⟩))) :=
    (c.isOpenEmbedding_toSpaceTime.continuous.tendsto _).comp (hzs.prodMk_nhds hτ)
  rw [← hxc] at hlim
  refine ⟨fun m => c.toSpaceTime (zs m, τ m), hlim, ?_⟩
  filter_upwards [hP] with m hm
  obtain ⟨hτm, hxm⟩ := hm
  have e : τ m = ⟨s m, hτm⟩ := by rw [hτdef, dite_eq_left hτm]
  refine ⟨?_, ?_⟩
  · rw [e, RegularChart.toSpaceTime_time]
  · rw [e]
    exact hxm.symm

end RicciFlow.Bamler.Structure
