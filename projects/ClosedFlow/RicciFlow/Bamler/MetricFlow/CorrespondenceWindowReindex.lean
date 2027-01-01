/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.MeasureTheory.WassersteinOne.AmbientOptimalCoupling
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
/-! # Ambient extension and reindexing

The ambient extension of a reindexed correspondence and the reindexing of the ambient extension
have the same embedding times, and at every common time the same cross-distances of embedded
points: both are the original ones (`extendAmbient_kernelTransportCost` at equal times). Hence
the ambient transport costs of embedded probabilities agree, and so does convergence of
conjugate heat flows, of measures and of points within the two correspondences. Only the public
cross-distance law of the ambient extension is used.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal

universe u v w w'

namespace MeasureTheory.ProbabilityMeasure

/-- Transport between isometric images is monotone in the cross-distances: a second pair of
isometric embeddings with no larger cross-distances has no larger transport cost. -/
theorem wassersteinOnePrimal_map_le_of_edist_le
    {X Y Z Z' : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z] [MetricSpace Z']
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Z'] [BorelSpace Z']
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {i : X → Z} {j : Y → Z}
    {i' : X → Z'} {j' : Y → Z'} (hi : Isometry i) (hj : Isometry j) (hi' : Isometry i')
    (hj' : Isometry j') (h : ∀ x y, edist (i' x) (j' y) ≤ edist (i x) (j y)) :
    wassersteinOnePrimal (μ.map i') (ν.map j') ≤ wassersteinOnePrimal (μ.map i) (ν.map j) := by
  obtain ⟨q, hq, hcost⟩ := exists_isCoupling_lintegral_edist_eq_of_isometry μ ν hi hj
  calc wassersteinOnePrimal (μ.map i') (ν.map j') ≤ ∫⁻ p, edist (i' p.1) (j' p.2) ∂q :=
        wassersteinOnePrimal_map_le_coupling_cost μ ν hq hi' hj'
    _ ≤ ∫⁻ p, edist (i p.1) (j p.2) ∂q := lintegral_mono fun p => h p.1 p.2
    _ = _ := hcost

end MeasureTheory.ProbabilityMeasure

noncomputable section
namespace Bamler.MetricFlow.Correspondence

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}

/-- Ambient enlargement keeps the cross-distance of two embedded points at a common time. -/
theorem edist_extendAmbient_embedding (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    (i j : ι) (t : C.commonTimes i j) (x : (F i).Slice (C.leftTime i j t))
    (y : (F j).Slice (C.rightTime i j t)) :
    edist ((C.extendAmbient hAB).embedding i ⟨t, t.2.1⟩ x)
        ((C.extendAmbient hAB).embedding j ⟨t, t.2.2⟩ y) =
      edist (C.embedding i ⟨t, t.2.1⟩ x) (C.embedding j ⟨t, t.2.2⟩ y) :=
  ((C.extendAmbient hAB).kernelTransportCost_self i j t (x, y)).symm.trans
    ((C.extendAmbient_kernelTransportCost hAB i j t t le_rfl (x, y)).trans
      (C.kernelTransportCost_self i j t (x, y)))

/-- The ambient extension of a reindexed correspondence and the reindexing of the ambient
extension give the same transport cost of any two embedded probabilities at a common time. -/
theorem wassersteinOnePrimal_extendAmbient_reindex (C : Correspondence.{u, v} F A)
    (hAB : A ⊆ B) {κ : Type w'} (f : κ → ι) (a b : κ) (t : (C.reindex f).commonTimes a b)
    (μ : ProbabilityMeasure ((F (f a)).Slice ((C.reindex f).leftTime a b t)))
    (ν : ProbabilityMeasure ((F (f b)).Slice ((C.reindex f).rightTime a b t))) :
    wassersteinOnePrimal (μ.map (((C.reindex f).extendAmbient hAB).embedding a ⟨t, t.2.1⟩))
        (ν.map (((C.reindex f).extendAmbient hAB).embedding b ⟨t, t.2.2⟩)) =
      wassersteinOnePrimal (μ.map (((C.extendAmbient hAB).reindex f).embedding a ⟨t, t.2.1⟩))
        (ν.map (((C.extendAmbient hAB).reindex f).embedding b ⟨t, t.2.2⟩)) := by
  have h : ∀ x y, edist (((C.reindex f).extendAmbient hAB).embedding a ⟨t, t.2.1⟩ x)
      (((C.reindex f).extendAmbient hAB).embedding b ⟨t, t.2.2⟩ y) =
        edist (((C.extendAmbient hAB).reindex f).embedding a ⟨t, t.2.1⟩ x)
          (((C.extendAmbient hAB).reindex f).embedding b ⟨t, t.2.2⟩ y) := fun x y =>
    ((C.reindex f).edist_extendAmbient_embedding hAB a b t x y).trans
      (C.edist_extendAmbient_embedding hAB (f a) (f b) t x y).symm
  have hL := ((C.reindex f).extendAmbient hAB).isometry_embedding
  have hR := ((C.extendAmbient hAB).reindex f).isometry_embedding
  exact le_antisymm
    (wassersteinOnePrimal_map_le_of_edist_le μ ν (hR a _) (hR b _) (hL a _) (hL b _)
      fun x y => (h x y).le)
    (wassersteinOnePrimal_map_le_of_edist_le μ ν (hL a _) (hL b _) (hR a _) (hR b _)
      fun x y => (h x y).ge)

/-- Conjugate heat flows converge within the ambient extension of a reindexed correspondence
exactly when they converge within the reindexing of the ambient extension. -/
theorem conjugateFlowConvergesWithinOnCompacts_extendAmbient_reindex_iff
    (C : Correspondence.{u, v} F A) (hAB : A ⊆ B) (f : Option ℕ → ι) (S : Option ℕ → Set ℝ)
    (hS : ∀ o, S o ⊆ I (f o)) (μ : ∀ o, ((F (f o)).restrict (hS o)).ConjugateHeatFlow)
    (J : Set ℝ) :
    ConjugateFlowConvergesWithinOnCompacts ((C.reindex f).extendAmbient hAB) S hS μ J ↔
      ConjugateFlowConvergesWithinOnCompacts ((C.extendAmbient hAB).reindex f) S hS μ J := by
  constructor
  · intro h a b hab
    obtain ⟨h1, h2, E, hE, hev, hvol, hW⟩ := h a b hab
    refine ⟨h1, h2, E, hE, hev, hvol, fun ε hε => (hW ε hε).mono
      fun n hn t htn ht0 hc htE => ?_⟩
    exact (C.wassersteinOnePrimal_extendAmbient_reindex hAB f (some n) none
      ⟨t, hc.1.1, hc.2.1⟩ _ _).ge.trans (hn t htn ht0 hc htE)
  · intro h a b hab
    obtain ⟨h1, h2, E, hE, hev, hvol, hW⟩ := h a b hab
    refine ⟨h1, h2, E, hE, hev, hvol, fun ε hε => (hW ε hε).mono
      fun n hn t htn ht0 hc htE => ?_⟩
    exact (C.wassersteinOnePrimal_extendAmbient_reindex hAB f (some n) none
      ⟨t, hc.1.1, hc.2.1⟩ _ _).le.trans (hn t htn ht0 hc htE)

/-- Measures converge within the ambient extension of a reindexed correspondence exactly when
they converge within the reindexing of the ambient extension. -/
theorem measureConvergesWithin_extendAmbient_reindex_iff (C : Correspondence.{u, v} F A)
    (hAB : A ⊆ B) (f : Option ℕ → ι) (T : ∀ o, I (f o))
    (μ : ∀ o, ProbabilityMeasure ((F (f o)).Slice (T o))) (J : Set ℝ) :
    ((C.reindex f).extendAmbient hAB).MeasureConvergesWithin T μ J ↔
      ((C.extendAmbient hAB).reindex f).MeasureConvergesWithin T μ J :=
  and_congr Iff.rfl (C.conjugateFlowConvergesWithinOnCompacts_extendAmbient_reindex_iff hAB f _
    (fun _ => inter_subset_left) _ J)

/-- Points converge within the ambient extension of a reindexed correspondence exactly when
they converge within the reindexing of the ambient extension. -/
theorem pointConvergesWithin_extendAmbient_reindex_iff (C : Correspondence.{u, v} F A)
    (hAB : A ⊆ B) (f : Option ℕ → ι) (T : ∀ o, I (f o)) (x : ∀ o, (F (f o)).Slice (T o))
    (J : Set ℝ) :
    ((C.reindex f).extendAmbient hAB).PointConvergesWithin T x J ↔
      ((C.extendAmbient hAB).reindex f).PointConvergesWithin T x J :=
  C.measureConvergesWithin_extendAmbient_reindex_iff hAB f T _ J

end Bamler.MetricFlow.Correspondence
