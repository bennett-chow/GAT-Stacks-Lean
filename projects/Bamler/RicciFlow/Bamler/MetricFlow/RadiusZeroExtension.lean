/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointConvergenceDiagonal
import RicciFlow.Bamler.MetricFlow.NaturalFirstCountable
import Mathlib.Topology.Sequences
/-! # Boundary continuity of a radius zero extension
Actual source representations and positive-liminf capture under every strict
subsequence force continuity at a point outside the chosen locus. The proof
uses the natural metric-flow topology and preserves the same correspondence.
Vanishing source limits are a special sufficient condition. No openness of
the locus or continuity of its radius is required for this boundary result.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
private theorem point_reindex_comp
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (σ κ : ℕ → ℕ)
    (z : (F none).SpaceTime) (xs : ∀ k, (F (some (σ (κ k)))).SpaceTime) :
    let X : ∀ o, (F (Option.map σ (Option.map κ o))).SpaceTime := fun o => match o with
      | none => z | some k => xs k
    let Y : ∀ o, (F (Option.map (σ ∘ κ) o)).SpaceTime := fun o => match o with
      | none => z | some k => xs k
    ((C.reindex (Option.map σ)).reindex (Option.map κ)).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J ↔
    (C.reindex (Option.map (σ ∘ κ))).PointConvergesWithin
      (fun o => (Y o).time) (fun o => (Y o).point) J := by
  intro X Y
  constructor <;> intro h <;> exact ⟨h.1, fun a b hab => h.2 a b hab⟩
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.SmoothConvergence
open Classical in
/-- Positive source liminf capture forces boundary continuity of the same zero extension. -/
theorem continuousAt_zeroExtension_of_source_liminf
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (P none).times.OrdConnected)
    (U : Set (P none).flow.SpaceTime) (g : U → ℝ≥0∞)
    (R : ∀ k, (P (some k)).flow.SpaceTime → ℝ≥0∞)
    (hrep : ∀ x : U, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend x.val xs o).time)
        (fun o => (extend x.val xs o).point) J ∧
      Tendsto (fun k => R k (xs k)) atTop (𝓝 (g x)))
    (z : (P none).flow.SpaceTime) (hz : z ∉ U)
    (hpositive : ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
        let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
          | none => z | some k => xs k
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J →
        0 < liminf (fun k => R (κ k) (xs k)) atTop → z ∈ U) :
    ContinuousAt (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) z := by
  classical
  change Tendsto _ (𝓝 z) (𝓝 (if hx : z ∈ U then g ⟨z, hx⟩ else 0))
  rw [dite_eq_right hz]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hout : z ∉ closure (Subtype.val '' {x : U | ε ≤ g x}) := by
    intro hc
    obtain ⟨η, hη, hηε⟩ := exists_between hε
    obtain ⟨zs, hzs, hzlim⟩ := mem_closure_iff_seq_limit.mp hc
    choose ws hw hval using hzs
    have hwlim : Tendsto (fun j => (ws j).val) atTop (𝓝 z) :=
      hzlim.congr' (Eventually.of_forall fun j => (hval j).symm)
    choose xs hx hR using fun j => hrep (ws j)
    obtain ⟨φ, κ, _hφ, hκ, hfloor, hconv⟩ := exists_pointConvergesWithin_diagonal
      C hI z (fun j => (ws j).val) hwlim xs hx (fun j k => η ≤ R k (xs j k))
      (fun j => (hR j).eventually (le_mem_nhds (hηε.trans_le (hw j))))
    apply hz
    apply hpositive κ hκ (fun j => xs (φ j) (κ j)) hconv
    exact hη.trans_le (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hfloor))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with x hx
  by_cases hxu : x ∈ U
  · rw [dite_eq_left hxu]
    apply le_of_lt
    apply lt_of_not_ge
    intro hεx
    exact hx (subset_closure ⟨⟨x, hxu⟩, hεx, rfl⟩)
  · rw [dite_eq_right hxu]
    exact zero_le

open Classical in
/-- Vanishing source limits along every strict subsequence imply boundary continuity. -/
theorem continuousAt_zeroExtension_of_source_limits
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (P none).times.OrdConnected)
    (U : Set (P none).flow.SpaceTime) (g : U → ℝ≥0∞)
    (R : ∀ k, (P (some k)).flow.SpaceTime → ℝ≥0∞)
    (hrep : ∀ x : U, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend x.val xs o).time)
        (fun o => (extend x.val xs o).point) J ∧
      Tendsto (fun k => R k (xs k)) atTop (𝓝 (g x)))
    (z : (P none).flow.SpaceTime) (hz : z ∉ U)
    (hzero : ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
        let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
          | none => z | some k => xs k
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J →
        Tendsto (fun k => R (κ k) (xs k)) atTop (𝓝 0)) :
    ContinuousAt (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) z := by
  apply continuousAt_zeroExtension_of_source_liminf C hI U g R hrep z hz
  intro κ hκ xs X hx hpos
  have hlim := hzero κ hκ xs hx
  have heq : liminf (fun k => R (κ k) (xs k)) atTop = 0 := hlim.liminf_eq
  exact False.elim ((not_lt_of_ge (le_of_eq heq)) hpos)
open Classical in
/-- Interior continuity and source capture give continuity of the same zero extension. -/
theorem continuousOn_zeroExtension_of_source_liminf
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (P none).times.OrdConnected)
    (U V : Set (P none).flow.SpaceTime) (hU : IsOpen U) (g : C(U, ℝ≥0∞))
    (R : ∀ k, (P (some k)).flow.SpaceTime → ℝ≥0∞)
    (hrep : ∀ x : U, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend x.val xs o).time)
        (fun o => (extend x.val xs o).point) J ∧
      Tendsto (fun k => R k (xs k)) atTop (𝓝 (g x)))
    (hpositive : ∀ z ∈ V, ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
        let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
          | none => z | some k => xs k
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J →
        0 < liminf (fun k => R (κ k) (xs k)) atTop → z ∈ U) :
    ContinuousOn (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) V := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases hzu : z ∈ U
  · have heq : (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) ∘
        (Subtype.val : U → (P none).flow.SpaceTime) = g := by
      funext x
      dsimp only [Function.comp_apply]
      rw [dite_eq_left x.property]
    exact hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
      (heq.symm ▸ g.continuous.continuousAt (x := (⟨z, hzu⟩ : U)))
  · exact continuousAt_zeroExtension_of_source_liminf C hI U g R hrep z hzu
      (hpositive z hz)
open Classical in
/-- Retain a fixed strict subsequence when extending the same continuous radius by zero. -/
theorem continuousOn_zeroExtension_of_source_liminf_subseq
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (P none).times.OrdConnected)
    (U V : Set (P none).flow.SpaceTime) (hU : IsOpen U) (g : C(U, ℝ≥0∞))
    (R : ∀ k, (P (some k)).flow.SpaceTime → ℝ≥0∞)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hrep : ∀ x : U, ∃ xs : ∀ k, (P (some (σ k))).flow.SpaceTime,
      (C.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (extend (P := fun o => P (Option.map σ o)) x.val xs o).time)
        (fun o => (extend (P := fun o => P (Option.map σ o)) x.val xs o).point) J ∧
      Tendsto (fun k => R (σ k) (xs k)) atTop (𝓝 (g x)))
    (hpositive : ∀ z ∈ V, ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ xs : ∀ k, (P (some (κ k))).flow.SpaceTime,
        let X : ∀ o, (P (Option.map κ o)).flow.SpaceTime := fun o => match o with
          | none => z | some k => xs k
        (C.reindex (Option.map κ)).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) J →
        0 < liminf (fun k => R (κ k) (xs k)) atTop → z ∈ U) :
    ContinuousOn (fun x => if hx : x ∈ U then g ⟨x, hx⟩ else 0) V := by
  apply continuousOn_zeroExtension_of_source_liminf (C.reindex (Option.map σ))
    hI U V hU g (fun k => R (σ k)) hrep
  intro z hz κ hκ xs X hx hrad
  have hc := (MetricFlow.Correspondence.point_reindex_comp C σ κ z xs).mp hx
  exact hpositive z hz (σ ∘ κ) (hσ.comp hκ) xs hc hrad
end Bamler.MetricFlowPair
