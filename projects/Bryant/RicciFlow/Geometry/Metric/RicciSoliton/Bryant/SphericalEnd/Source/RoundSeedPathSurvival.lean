/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedTransferredPath
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedWorldlineLimit
import Mathlib.Topology.Order.IsLUB

/-! # Spatial propagation of worldline survival on an everywhere regular round seed -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace Manifold Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Geometry DifferentialGeometry
open scoped Topology NNReal
universe u
namespace BryantBlueprint
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hI : V.times.OrdConnected) (hN : V.times.Nontrivial)
    (hc : ∀ φ ψ : V.flow.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
local notation "𝒮" => V.flow.regularPartSpacetime hI hN hc

/-- Worldline survival propagates along an arbitrary Lipschitz initial spatial
path. Only the two endpoints of the time interval are prescribed and intermediate
slices need not have a chosen round isometry. -/
theorem survives_at_end_of_path (hround : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry V)
    (hdom : Iio (0 : ℝ) ⊆ V.times)
    (hreg : ∀ z : V.flow.SpaceTime, (z.time : ℝ) < 0 → V.flow.IsRegularPoint z)
    {t s : ℝ} {n : ℕ} (α : ℝ → SliceManifold V.flow t n) (hα : Continuous α) (ht : t < 0)
    (hs : s < 0) {K : ℝ≥0}
    (hK : LipschitzWith K (fun v => SliceManifold.toSlice (hdom ht) (α v)))
    (hstart : s ∈ (𝒮).survivalTimes (α 0 : V.flow.regularPart)) :
    s ∈ (𝒮).survivalTimes (α 1 : V.flow.regularPart) := by
  classical
  let A := {v : ℝ | s ∈ (𝒮).survivalTimes (α v : V.flow.regularPart)}
  have hA : IsOpen A := ((𝒮).isOpen_setOf_mem_survivalTimes t s).preimage
    ((SliceManifold.continuous_toSpacetimeSlice hI hN hc).comp hα)
  apply Icc_subset_of_no_first_failure (b := 1) hA hstart _ (right_mem_Icc.mpr zero_le_one)
  intro m hm hprefix
  obtain ⟨u, hu, hum, hu₀⟩ := exists_seq_strictMono_tendsto' hm.1
  let J := uIcc t s
  let R := fun r : J => (⟨r, hdom (r.2.2.trans_lt (max_lt ht hs))⟩ : V.times)
  have hn (r : J) : (r : ℝ) < 0 := r.2.2.trans_lt (max_lt ht hs)
  let γ := fun i => (𝒮).survivalPoint (α (u i) : V.flow.regularPart)
  have hsur (v : ℝ) (hv : v ∈ Ico 0 m) :
      J ⊆ (𝒮).survivalTimes (α v : V.flow.regularPart) := by
    have h := hprefix hv
    intro r hr
    apply RicciFlowSpacetime.mem_survivalTimes_of_mem_uIcc (𝓢 := 𝒮) (t' := s) h
    simpa only [regularPartSpacetime_time, (α v).time_val] using hr
  have hγ (i : ℕ) : (𝒮).IsWorldlineOn (γ i) J :=
    RicciFlowSpacetime.isWorldlineOn_survivalPoint (hsur _ ⟨(hum i).1.le, (hum i).2⟩)
  let j := fun (r : J) (x : V.flow.Slice (R r)) =>
    (⟨⟨R r, x⟩, hreg _ (hn r)⟩ : V.flow.regularPart)
  have hj (r : J) : Continuous (j r) := by
    apply Continuous.subtype_mk
    apply V.flow.continuous_sliceInclusion
    apply isLeftAccumulationTime_of_Ioo_subset (show (r : ℝ)-1 < r by linarith)
    exact fun v hv => hdom (hv.2.trans (hn r))
  let x := fun (r : J) i => regularMove hI hN hc (α (u i)) (R r)
    (hsur _ ⟨(hum i).1.le, (hum i).2⟩ r.2)
  have hx (r : J) (i : ℕ) : j r (x r i) = γ i r := by
    apply Subtype.ext
    exact mk_regularMove hI hN hc _ (R r) _
  have hC (r : J) : CauchySeq (x r) :=
    cauchy_regularMove_on_prefix hI hN hc hround e hdom (R r) α hα ht (hn r) hK
      (fun v hv => hsur v hv r.2) u hu.monotone (fun i => ⟨(hum i).1.le, (hum i).2⟩) hu₀
  obtain ⟨c, hworld, hlim⟩ := RicciFlowSpacetime.exists_worldline_of_fiberwise_cauchy
    (S := 𝒮) ordConnected_uIcc hγ (fun r : J => V.flow.Slice (R r)) j hj x hx hC
  have hit (i : ℕ) : γ i t = (α (u i) : V.flow.regularPart) := by
    simpa only [regularPartSpacetime_time, (α (u i)).time_val] using
      (𝒮).survivalPoint_time (α (u i) : V.flow.regularPart)
  have h₀ : c t = (α m : V.flow.regularPart) := by
    let := (𝒮).t2Space
    refine tendsto_nhds_unique (hlim t left_mem_uIcc) ?_
    exact ((SliceManifold.continuous_val.comp hα).continuousAt.tendsto.comp hu₀).congr'
      (Eventually.of_forall fun i => (hit i).symm)
  have htime : (𝒮).time (α m : V.flow.regularPart) = t := (α m).time_val
  have hmove : (𝒮).SurvivesTo (α m) s (c s) :=
    ⟨c, htime.symm ▸ hworld, htime.symm ▸ h₀, rfl⟩
  exact hmove.mem_survivalTimes

end BryantBlueprint
