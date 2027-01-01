/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeCoverNullAePiece
import RicciFlow.Bamler.Structure.LimitRowWindowNullAe

/-! # The window a.e. null condition over a space-time cover of `𝒮*` and the pole mass bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit` (b)
for almost every time (l.4996, proof l.5017), on limit-row windows, at `Δ = 1`.

* `LimitRowWindowPoleMassStatement E` (hypothesis): `Lem_nu_Pstar_bound` (l.4668–4673) for the
  window pole flow, at every window time below a later window time;
* `LimitRowWindowStarSpaceTimeCoverStatement E` (hypothesis): a space-time cover of
  `𝒮* = 𝒳 ∖ smoothSet` on the window with exponent `Δ = 1` (`SetSpaceTimeCoverAt`, the shape of
  `thm1528StarCoverPoleOne`);
* `limitRowWindowNullAe_of_spaceTimeCover`: `LimitRowWindowNullAeStatement E` over them, through
  the Fubini step `ae_kernel_eq_zero_of_spaceTimeCover`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Hypothesis: the pole mass bound on limit-row windows** (`Lem_nu_Pstar_bound`,
l.4668–4673): at every window time below a later window time. -/
def LimitRowWindowPoleMassStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ t : (limitRowWindow Z φ R M a none).times,
        (∃ t' ∈ (limitRowWindow Z φ R M a none).times, (t : ℝ) < t') →
        PoleParabolicMassBoundAt (limitRowWindow Z φ R M a none).flow
          (limitRowWindow Z φ R M a none).conjugate (Module.finrank ℝ E) t

variable (E) in
/-- **Hypothesis: a space-time cover of `𝒮*` on limit-row windows, `Δ = 1`** (Theorem 15.28(a),
centres in `𝒮*`). -/
def LimitRowWindowStarSpaceTimeCoverStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ)
      (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial),
      SetSpaceTimeCoverAt (limitRowWindow Z φ R M a none).flow
        {z | z ∉ smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
          hS.ordConnected_times hIn hS.regularPartsCompatible'}
        (Module.finrank ℝ E) 1

/-- **The window a.e. null condition over a space-time cover of `𝒮*` and the pole mass
bound** (l.5017 at `Δ = 1`, for almost every time). -/
theorem limitRowWindowNullAe_of_spaceTimeCover
    (hmass : LimitRowWindowPoleMassStatement.{u} E)
    (hcover : LimitRowWindowStarSpaceTimeCoverStatement.{u} E) :
    LimitRowWindowNullAeStatement.{u} E := by
  intro _ Y Z hlim φ R C hX a M hS hIn z
  exact ae_kernel_eq_zero_of_spaceTimeCover (limitRowWindow Z φ R M a none).flow
    (limitRowWindow Z φ R M a none).conjugate _
    (hmass Y Z hlim φ R C hX a M hS) (hcover Y Z hlim φ R C hX a M hS hIn) z

end RicciFlow.Bamler.Structure
