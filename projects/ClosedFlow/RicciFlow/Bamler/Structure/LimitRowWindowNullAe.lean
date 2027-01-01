/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWindowNash
import RicciFlow.Bamler.Structure.NashSmallScalePrime
import RicciFlow.Bamler.Structure.LimitRowRegularStarAssembly
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.Nash1545Closed

/-! # The window small-scale step over an almost-everywhere null condition

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5323) uses `ν_{z; t - r²}(𝒮*) = 0` only for almost every `r`. The coordinator's
route (`Δ = 1`, cycle-free; `canonicalSplittingRegularity_one`) obtains this from a space-time
cover of `𝒮*` (`thm1528StarCoverPoleOne`), not from slice covers at `Δ ≥ 2`, whose splitting
regularity passes through `ℛ ⊆ ℛ*`.

* `LimitRowWindowNullAeStatement E` (**child**): on limit-row windows, for almost every earlier
  time `s`, the conjugate heat kernel at `z` gives `𝒮*_s` measure zero.
* `limitRowWindowNullAe_of_prime`: it is the window specialization of
  `NashSmallScaleNullAeStatement'`, so it is no stronger.
* `limitRowWindowSmallScale_of_nullAe`: `LimitRowWindowSmallScaleStatement E` over it and the
  primed lower bound `NashSmallScaleLowerBoundStatement'`.
* `limitRowRegularStar_of_nullAe`: `ℛ ⊆ ℛ*` on limit rows over the same two children.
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

variable (E) in
/-- **Child: the almost-everywhere null condition on limit-row windows** (Bamler III
`Thm_SS_dimension_bound_limit` (b), l.4996, in the a.e. form used by `Thm_NN_in_limit` (c)).
For every window point `z`, for almost every earlier window time `s`,
`ν_{z;s}(𝒮*_s) = 0`, where `𝒮*` is the complement of `smoothSet`.

*Why true:* a space-time cover of `𝒮*` by `N ≲ r^{-n-1-ε}` parabolic balls of volume
`≍ r^{n+2}` (Theorem 15.28 at `Δ = 1`), with the pole mass bound, makes `𝒮*` null for
`dν_{z} ⊗ ds`; Fubini gives a.e. slice nullity. -/
def LimitRowWindowNullAeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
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

/-- The window null condition is the window specialization of the primed one. -/
theorem limitRowWindowNullAe_of_prime
    (h : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleNullAeStatement'.{u} E) :
    LimitRowWindowNullAeStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hS hIn z
  exact h (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
    (∅ ∩ Ioo a 0) hS hIn 1 Y one_pos (limitRowWindowNashSupportRow' Z φ R M a)
    ⟨0, fun _ => le_rfl⟩ z

/-- **The window small-scale step over the a.e. null condition and the primed lower bound.** -/
theorem limitRowWindowSmallScale_of_nullAe (hnull : LimitRowWindowNullAeStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    LimitRowWindowSmallScaleStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS hIn z hz ε hε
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
    ((hnull Y Z hlim φ R C hX a M hS hIn z).mono fun s h hs hlt _ => h hs hlt) hδ
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  exact ⟨r, hr, hbase, h0, hB r hr hrδ hbase h0⟩

variable (E) in
/-- **`ℛ ⊆ ℛ*` on limit rows over the a.e. null condition and the primed lower bound.** -/
theorem limitRowRegularStar_of_nullAe (hnull : LimitRowWindowNullAeStatement.{u} E)
    (hlow : ∀ [NeZero (Module.finrank ℝ E)], NashSmallScaleLowerBoundStatement'.{u} E) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_children
    (limitRowWindowNashTransfer_of_children (limitRowWindowEntropyConvergence E)
      (limitRowWindowSmallScale_of_nullAe hnull hlow))
    limitRowWindowRowChart

end RicciFlow.Bamler.Structure
