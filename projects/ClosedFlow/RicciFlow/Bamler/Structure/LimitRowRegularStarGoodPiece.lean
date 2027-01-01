/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularStarGoodCover
import RicciFlow.Bamler.Structure.LimitRowWindowPoleMass
import RicciFlow.Bamler.Structure.Nash1545Closed
import RicciFlow.Bamler.Structure.LimitRowWindowNullAe
import RicciFlow.Bamler.Structure.LimitRowRegularStarRadius

/-! # `ℛ ⊆ ℛ*` on the windows of one sequence, over its space-time cover of `𝒮*`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit`
(b) for almost every time (l.4996, proof l.5017), Theorem `Thm_NN_in_limit` (a)–(c) (l.5245,
proof l.5276–5323) and Corollary `Cor_RRstar_RR` (l.5264), for one fixed slab limit
`(φ, R, C)` and its windows whose slabs start below `a`. These are the per-sequence ("At")
siblings of the all-sequence chain of `LimitRowWindowNullAe.lean`, `LimitRowWindowNash.lean`,
`LimitRowRegularStarRadius.lean` and `LimitRowRegularStar.lean`, with the same proofs.

* `limitRowWindowNullAeAt_of_cover`: a.e. slice nullity from the cover and the proved pole mass
  bound `limitRowWindowPoleMass`;
* `limitRowWindowSmallScaleAt_of_nullAe`: `Thm_NN_in_limit` (c), over the primed lower bound
  `NashSmallScaleLowerBoundStatement'`;
* `limitRowWindowNashTransferAt_of_smallScale`: with the proved (a),
  `limitRowWindowEntropyConvergence`;
* `limitRowWindowRadiusTransferAt_of_nashTransfer`: Bamler I Theorem 10.2;
* `limitRowRegularStarAt_of_radiusTransfer`: with the proved chart realization;
* `limitRowRegularStarAt_of_cover`: the composite.

Inputs at other sequences: none. The unconditional inputs `limitRowWindowPoleMass`,
`limitRowWindowEntropyConvergence` and `limitRowWindowChartRealization` are used at `(φ, R, C)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The a.e. null condition on the windows of `(φ, R, C)`**: the window form of
`LimitRowWindowNullAeStatement`, for windows whose slabs start below `a`. -/
def LimitRowWindowNullAeAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    ∀ (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (z : (limitRowWindow Z φ R M a none).flow.SpaceTime),
      ∀ᵐ s : ℝ, ∀ hs : s ∈ (limitRowWindow Z φ R M a none).times,
        ∀ hlt : s < (z.time : ℝ),
        (limitRowWindow Z φ R M a none).flow.kernel ⟨s, hs⟩ z.time
            (show s ≤ (z.time : ℝ) from hlt.le) z.point
          {y | (⟨⟨s, hs⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
              hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0

/-- **Small entropy at small good scales on the windows of `(φ, R, C)`**: the window form of
`LimitRowWindowSmallScaleStatement`, for windows whose slabs start below `a`. -/
def LimitRowWindowSmallScaleAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    ∀ (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (z : (limitRowWindow Z φ R M a none).flow.SpaceTime),
      z ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        ∃ hbase : (z.time : ℝ) - r ^ 2 ∈ (limitRowWindow Z φ R M a none).times,
        (limitRowWindow Z φ R M a none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
              smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
                hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 ∧
        -ε ≤ limitPointedNash (limitRowWindow Z φ R M a none).flow (Module.finrank ℝ E) z
          (r ^ 2)

/-- **The Nash-entropy transfer on the windows of `(φ, R, C)`**: the window form of
`LimitRowWindowNashTransferStatement`, for windows whose slabs start below `a`. -/
def LimitRowWindowNashTransferAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
      W none ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
        (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
        -ε ≤ pointedNashEntropy (Z (φ (k + M))).S.base.metric (Z (φ (k + M))).K
          ((Z (φ (k + M))).T + (W (some k)).time - r ^ 2)
          ((Z (φ (k + M))).T + (W (some k)).time)
          (limitRowWindowRowPoint Z φ R M a k (W (some k)))

/-- **Radius transfer on the windows of `(φ, R, C)`**: the window form of
`LimitRowWindowRadiusTransferStatement`, for windows whose slabs start below `a`. -/
def LimitRowWindowRadiusTransferAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
      W none ∈ (limitRowWindow Z φ R M a none).flow.regularPart →
      (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
        (fun o => (W o).time) (fun o => (W o).point) (∅ ∩ Ioo a 0) →
      0 < liminf (fun k => curvatureRadius (Z (φ (k + M))).S
        (limitRowWindowRowPoint Z φ R M a k (W (some k)))
        ((Z (φ (k + M))).T + (W (some k)).time)) atTop

/-- **`ℛ ⊆ ℛ*` on the windows of `(φ, R, C)`**: the window form of
`LimitRowRegularStarStatement`, for windows whose slabs start below `a`. -/
def LimitRowRegularStarAtStatement [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      (limitRowWindow Z φ R M a none).flow.regularPart ⊆
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat

section At

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}

/-- **The a.e. null condition on the windows of `(φ, R, C)` from its cover of `𝒮*`** and the
proved pole mass bound (`limitRowWindowNullAe_of_spaceTimeCover` at one sequence). -/
theorem limitRowWindowNullAeAt_of_cover
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C)
    (hcover : LimitRowWindowStarSpaceTimeCoverAtStatement Z φ R C) :
    LimitRowWindowNullAeAtStatement Z φ R C := by
  intro a M hlt hS hIn z
  exact ae_kernel_eq_zero_of_spaceTimeCover (limitRowWindow Z φ R M a none).flow
    (limitRowWindow Z φ R M a none).conjugate _
    (limitRowWindowPoleMass.{u} E Y Z hlim φ R C hZ a M hS) (hcover a M hlt hS hIn) z

/-- **The small-scale step on the windows of `(φ, R, C)`** over its a.e. null condition and
the primed lower bound (`limitRowWindowSmallScale_of_nullAe` at one sequence). -/
theorem limitRowWindowSmallScaleAt_of_nullAe (hnull : LimitRowWindowNullAeAtStatement Z φ R C)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    LimitRowWindowSmallScaleAtStatement Z φ R C := by
  intro a M hlt hS hIn z hz ε hε
  obtain ⟨δ, hδ, hB⟩ := hlow (limitRowWindow Z φ R M a)
    (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos
    (limitRowWindowNashSupportRow' Z φ R M a) ⟨0, fun _ => le_rfl⟩ z hz
    (limitRowWindow_htop z) ε hε
  have hT := hS.ordConnected_times none
  have hlow' : ∃ s ∈ (limitRowWindow Z φ R M a none).times, s < (z.time : ℝ) := by
    obtain ⟨s, hs, hst⟩ := hS.leftOpen none _ ((limitRowWindow Z φ R M a none).subset z.time.2)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨r, hr, hrδ, hbase, hQ⟩ := exists_small_scale_of_ae hT z.time.2 hlow'
    (fun s hs => ∀ hlt : s < (z.time : ℝ),
      (limitRowWindow Z φ R M a none).flow.kernel ⟨s, hs⟩ z.time
          (show s ≤ (z.time : ℝ) from hlt.le) z.point
        {y | (⟨⟨s, hs⟩, y⟩ : (limitRowWindow Z φ R M a none).flow.SpaceTime) ∉
          smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    ((hnull a M hlt hS hIn z).mono fun s h hs hlt' _ => h hs hlt') hδ
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  exact ⟨r, hr, hbase, h0, hB r hr hrδ hbase h0⟩

/-- **The Nash-entropy transfer on the windows of `(φ, R, C)`** over its small-scale step and
the proved window entropy convergence (`limitRowWindowNashTransfer_of_children`). -/
theorem limitRowWindowNashTransferAt_of_smallScale
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hc : LimitRowWindowSmallScaleAtStatement Z φ R C) :
    LimitRowWindowNashTransferAtStatement Z φ R C := by
  intro a M hlt hS W hW hconv ε hε
  have hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (W o).time.2⟩
  obtain ⟨r, hr, hbase, hnull, hN⟩ := hc a M hlt hS hIn (W none) hW (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  have hlim' := limitRowWindowEntropyConvergence.{u} E Y Z hlim φ R C hZ a M hS hIn W r hr
    hbase hconv hnull
  have hlt' : -ε < limitPointedNash (limitRowWindow Z φ R M a none).flow
      (Module.finrank ℝ E) (W none) (r ^ 2) := by
    linarith
  filter_upwards [hlim'.eventually (lt_mem_nhds hlt')] with k hk
  exact hk.le

/-- **Radius transfer on the windows of `(φ, R, C)`** over its Nash-entropy transfer
(`limitRowWindowRadiusTransfer_of_nashTransfer` at one sequence). -/
theorem limitRowWindowRadiusTransferAt_of_nashTransfer
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hX : IsLimitRowSlabLimit Z φ R C) (hnash : LimitRowWindowNashTransferAtStatement Z φ R C) :
    LimitRowWindowRadiusTransferAtStatement Z φ R C := by
  intro a M hlt hS W hW hconv
  obtain ⟨ε, hε, -, hreg⟩ := exists_entropy_regularity_scale_model.{u} (E := E)
  obtain ⟨r, hr, hev⟩ := hnash a M hlt hS W hW hconv ε hε
  have hstart : Tendsto (fun k => (Z (φ (k + M))).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      (hX.1.tendsto_atTop.comp (tendsto_add_atTop_nat M))
  have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (ε * r) ≤ curvatureRadius (Z (φ (k + M))).S
      (limitRowWindowRowPoint Z φ R M a k (W (some k)))
      ((Z (φ (k + M))).T + (W (some k)).time) := by
    filter_upwards [hev, hstart.eventually_le_atBot (a - r ^ 2)] with k hk hk2
    have hmem : ((W (some k)).time : ℝ) ∈ Icc (Z (φ (k + M))).shiftStart 0 ∩ Ioo a 0 :=
      (W (some k)).time.2.1
    have hT := (Z (φ (k + M))).shiftStart_eq
    refine hreg (Z (φ (k + M))).M (Z (φ (k + M))).D (Z (φ (k + M))).S
      (Z (φ (k + M))).interval (Z (φ (k + M))).regular (Z (φ (k + M))).flow
      (Z (φ (k + M))).K (Z (φ (k + M))).kernel _ _ r hr ?_ hk
    intro s hs
    apply (Z (φ (k + M))).window
    constructor
    · linarith [hs.1, hmem.2.1]
    · linarith [hs.2, hmem.1.2]
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε * r) := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.trans_le (le_liminf_of_le (by isBoundedDefault) hrad)

/-- **`ℛ ⊆ ℛ*` on the windows of `(φ, R, C)`** over its radius transfer and the proved chart
realization (`limitRowRegularStar_of_radiusTransfer` at one sequence). -/
theorem limitRowRegularStarAt_of_radiusTransfer
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hX : IsLimitRowSlabLimit Z φ R C) (htr : LimitRowWindowRadiusTransferAtStatement Z φ R C) :
    LimitRowRegularStarAtStatement Z φ R C := by
  intro a M hlt hS hI hIn hcompat xInf hx
  obtain ⟨W, hW, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated xInf
  subst hW
  obtain ⟨r, α, hr, hα, hc⟩ := limitRowWindowChartRealization Y Z hlim φ R C hX a M hS W hconv
    (htr a M hlt hS W hx hconv)
  exact isSmoothAt_of_eventually_chart_bounds W hconv (limitRowWindow_htop (W none))
    hr hα hc

/-- **`ℛ ⊆ ℛ*` on the windows of `(φ, R, C)` over its cover of `𝒮*`** and the primed lower
bound. -/
theorem limitRowRegularStarAt_of_cover
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C)
    (hcover : LimitRowWindowStarSpaceTimeCoverAtStatement Z φ R C) :
    LimitRowRegularStarAtStatement Z φ R C :=
  limitRowRegularStarAt_of_radiusTransfer hlim hZ
    (limitRowWindowRadiusTransferAt_of_nashTransfer hlim hZ
      (limitRowWindowNashTransferAt_of_smallScale hlim hZ
        (limitRowWindowSmallScaleAt_of_nullAe (limitRowWindowNullAeAt_of_cover hlim hZ hcover)
          hlow)))

/-- **`ℛ ⊆ ℛ*` on the windows of a good sequence of rows ending at their pole**, over the
primed lower bound only. -/
theorem limitRowRegularStarAt_of_pole
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E)
    (hpole : ∀ i, IsGreatest (Z i).D.carrier (Z i).T)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hgood : IsLimitRowRadiusGood Z φ R C) :
    LimitRowRegularStarAtStatement Z φ R C :=
  limitRowRegularStarAt_of_cover hlow hlim hZ
    (limitRowWindowStarSpaceTimeCoverAt_of_pole hpole hlim hZ hgood)

end At

end RicciFlow.Bamler.Structure
