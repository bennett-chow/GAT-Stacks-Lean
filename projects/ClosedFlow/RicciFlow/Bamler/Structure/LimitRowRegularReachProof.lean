/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLinesChildren
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting
import RicciFlow.Bamler.MetricFlow.PointRepresentation
import RicciFlow.Bamler.MetricFlow.ChangeOfBasepointCompact
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # Leaf (c) of (S2′), proved: points are reached within the correspondence

Bamler II, arXiv:2008.09298v2, Theorem 9.31 (here only its point-approximation input, journal
Theorem 6.19). `limitRowRegularReach` proves `LimitRowRegularReachStatement`
(`CentredPastTiedLinesChildren.lean`).

*Proof.* Along `κ`, the reindexed family `limitRowFamily Z φ R (· .map κ)` still converges
within `C.reindex (Option.map κ)` on compact time-intervals
(`ConvergesWithinOnCompacts.comp_strictMono`); its limit `R` is `H_n`-concentrated (the
compactness bounds of the `𝔽`-limit) and so is every row (`slabFlow_isHConcentrated`, restricted
to the support). Every row is defined at the constant time `𝔱(x)` (`shiftStart ≤ 𝔱(x) < 0`), so
journal Theorem 6.19 (`ConvergesWithinOnCompacts.exists_pointConvergesWithin`) gives ONE sequence
of row points at time `𝔱(x)` converging within the correspondence to `x`, along the full `κ`.
Neither the regularity of `x` nor tolerances tending to zero are used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Leaf (c), proved** (Bamler II Theorem 9.31 through journal Theorem 6.19): every point of
negative time at which all rows along `κ` live is reached within `C` by one fixed sequence of
row points at its time, along the full `κ`. -/
theorem limitRowRegularReach : LimitRowRegularReachStatement.{u} E := by
  intro _ Y Z φ R C hlim κ hκ x _hx hxneg hstart
  have hconv := hlim.2.2.2.2.2.2.2.comp_strictMono hκ
  have hH : ∀ o : Option ℕ, (limitRowFamily Z φ R (o.map κ)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) := by
    intro o
    cases o with
    | none => exact (hlim.2.2.2.1 ∅ (empty_subset _)).concentrated
    | some n => exact (Z (φ (κ n))).slabFlow_isHConcentrated.restrictSupport _
  let t : Option ℕ → ℝ := fun _ => (x.time : ℝ)
  have ht : ∀ o, t o ∈ (limitRowFamily Z φ R (o.map κ)).times := by
    intro o
    cases o with
    | none => exact x.time.2
    | some n => exact (Z (φ (κ n))).slabPair_isFullyDefinedOn ⟨hstart n, hxneg.le⟩
  have hI : (Option.elim (Option.map κ none) (Iic (0 : ℝ))
      (fun k => Icc (Z (φ k)).shiftStart 0)).OrdConnected := ordConnected_Iic
  obtain ⟨xs, hxs, hpt⟩ := hconv.exists_pointConvergesWithin t ht hI hH tendsto_const_nhds
    x.point
  let ys : ∀ n, (Z (φ (κ n))).slabPair.flow.SpaceTime := fun n =>
    ⟨⟨t (some n), ht (some n)⟩, xs (some n)⟩
  refine ⟨fun n => Subtype.val (ys n).point, ys, fun n => ⟨rfl, rfl⟩, ?_⟩
  have hfam : (fun o => MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowFamily Z φ R (o.map κ)) x ys o) =
      fun o => (⟨⟨t o, ht o⟩, xs o⟩ : (limitRowFamily Z φ R (o.map κ)).flow.SpaceTime) := by
    funext o
    cases o with
    | none =>
      change x = ⟨⟨t none, ht none⟩, xs none⟩
      rw [hxs]
    | some n => rfl
  exact (pointConvergesWithin_congr hfam ∅).mpr hpt

end RicciFlow.Bamler.Structure
