/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteMeasureCover
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Doubling

/-! Finite almost-coverings by disjoint balls selected at admissible small scales. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace MeasureTheory

/-- Uniform local doubling and arbitrarily fine admissible radii produce an
actual finite disjoint family of closed balls with arbitrarily small uncovered
mass. The admissibility predicate is retained at every chosen center and radius. -/
theorem exists_finite_disjoint_closedBall_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (P : X → ℝ → Prop)
    (hfine : ∀ x ∈ S, ∀ δ > (0 : ℝ), ∃ r, 0 < r ∧ r < δ ∧ P x r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧
      (∀ a ∈ v, a.1 ∈ S ∧ 0 < a.2 ∧ P a.1 a.2) ∧
      v.PairwiseDisjoint (fun a => closedBall a.1 a.2) ∧
      μ (S \ ⋃ a ∈ v, closedBall a.1 a.2) < ε := by
  classical
  let R := IsUnifLocDoublingMeasure.scalingScaleOf μ 3
  have hR : 0 < R := IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 3
  let t : Set (X × ℝ) := {a | a.1 ∈ S ∧ 0 < a.2 ∧ a.2 ≤ R ∧ P a.1 a.2}
  have hsmall : ∀ x ∈ S, ∀ δ > (0 : ℝ),
      ∃ a ∈ t, a.2 ≤ δ ∧ a.1 = x := by
    intro x hx δ hδ
    obtain ⟨r, hr, hrδ, hP⟩ := hfine x hx (min δ R) (lt_min hδ hR)
    exact ⟨(x, r), ⟨hx, hr, (hrδ.trans_le (min_le_right _ _)).le, hP⟩,
      (hrδ.trans_le (min_le_left _ _)).le, rfl⟩
  obtain ⟨u, hut, huc, hud, hcover⟩ := Vitali.exists_disjoint_covering_ae μ S t
    (IsUnifLocDoublingMeasure.scalingConstantOf μ 3) Prod.snd Prod.fst
    (fun a => closedBall a.1 a.2) (fun _ _ => Subset.rfl)
    (fun a ha => IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ
      (by norm_num : (3 : ℝ) ∈ Ioc 0 3) ha.2.2.1)
    (fun a ha => (nonempty_ball.mpr ha.2.1).mono ball_subset_interior_closedBall)
    (fun _ _ => isClosed_closedBall) hsmall
  let : Countable u := huc.to_subtype
  have hcov : μ (S \ ⋃ a : u, closedBall a.val.1 a.val.2) = 0 := by
    simpa only [iUnion_subtype] using hcover
  obtain ⟨q, hq⟩ := exists_finset_measure_sdiff_lt μ hS hfin
    (fun a : u => closedBall a.val.1 a.val.2)
    (fun _ => isClosed_closedBall.measurableSet) hcov hε
  let v : Set (X × ℝ) := Subtype.val '' (q : Set u)
  have hvu : v ⊆ u := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  refine ⟨v, q.finite_toSet.image _, ?_, fun _ ha _ hb hab => hud (hvu ha) (hvu hb) hab, ?_⟩
  · intro a ha
    have hh := hut (hvu ha)
    exact ⟨hh.1, hh.2.1, hh.2.2.2⟩
  · simpa only [v, biUnion_image, Finset.mem_coe] using hq
end MeasureTheory
