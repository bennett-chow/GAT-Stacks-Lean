/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.MeasureTheory.WassersteinOne.AmbientOptimalCoupling
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
/-! # Singleton-time insertion preserves compact and strict-past convergence

The terminal modification from completed paper II is applied to actual
comparisons on each compact time window. Its new terminal couplings use the
singleton probabilities; all earlier transport costs are preserved. Point
convergence below that time is preserved for arbitrary conjugate probabilities.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A W J : Set ℝ}
  (C : Correspondence.{u, v} F A) (T : ℝ) (hTA : T ∈ A)
  (hI : ∀ i, T ∈ I i) (hsub : ∀ i, Subsingleton ((F i).Slice ⟨T, hI i⟩))
  {i j : ι} {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}

private abbrev oldWindow := C.restrictTime (inter_subset_left : A ∩ W ⊆ A)
private abbrev newWindow :=
  (C.insertPoint T subset_rfl hTA hI hsub).restrictTime (inter_subset_left : A ∩ W ⊆ A)

private theorem window_defined
    (D : (oldWindow (W := W) C).AdmissibleComparison i j μ ν (J ∩ W) r) :
    (A ∩ W) \ (D.exceptional \ {T}) ⊆ (newWindow (W := W) C T hTA hI hsub).commonTimes i j := by
  intro t ht
  by_cases htT : t = T
  · exact ⟨⟨Or.inl htT, ht.1⟩, ⟨Or.inl htT, ht.1⟩⟩
  · have hold := D.defined ⟨ht.1, fun he => ht.2 ⟨he, htT⟩⟩
    exact ⟨⟨Or.inr hold.1.1, ht.1⟩, ⟨Or.inr hold.2.1, ht.1⟩⟩

private def window_coupling
    (D : (oldWindow (W := W) C).AdmissibleComparison i j μ ν (J ∩ W) r)
    (t : ((A ∩ W) \ (D.exceptional \ {T}) : Set ℝ)) :
    Measure ((F i).Slice ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain i
      (window_defined C T hTA hI hsub D t.2).1)⟩ ×
      (F j).Slice ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain j
      (window_defined C T hTA hI hsub D t.2).2)⟩) := by
  classical
  exact if ht : (t : ℝ) = T then
    (μ.probability ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain i
      (window_defined C T hTA hI hsub D t.2).1)⟩ : Measure _).prod
    (ν.probability ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain j
      (window_defined C T hTA hI hsub D t.2).2)⟩ : Measure _)
  else D.coupling ⟨t, t.2.1, fun he => t.2.2 ⟨he, ht⟩⟩

private theorem window_coupling_law
    (D : (oldWindow (W := W) C).AdmissibleComparison i j μ ν (J ∩ W) r)
    (t : ((A ∩ W) \ (D.exceptional \ {T}) : Set ℝ)) :
    (window_coupling C T hTA hI hsub D t).IsCoupling
      (μ.probability ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain i
        (window_defined C T hTA hI hsub D t.2).1)⟩)
      (ν.probability ⟨t, ((newWindow (W := W) C T hTA hI hsub).subset_domain j
        (window_defined C T hTA hI hsub D t.2).2)⟩) := by
  classical
  unfold window_coupling
  split_ifs with ht
  · exact Measure.isCoupling_prod _ _
  · exact D.isCoupling ⟨t, t.2.1, fun he => t.2.2 ⟨he, ht⟩⟩

private def window_comparison
    (D : (oldWindow (W := W) C).AdmissibleComparison i j μ ν (J ∩ W) r) :
    (newWindow (W := W) C T hTA hI hsub).AdmissibleComparison i j μ ν ((insert T J) ∩ W) r where
  positive := D.positive
  exceptional := D.exceptional \ {T}
  measurable_exceptional := D.measurable_exceptional.diff (measurableSet_singleton
      T).nullMeasurableSet
  exceptional_subset := sdiff_subset.trans D.exceptional_subset
  retained t ht := by
    rcases ht.1 with htT | htJ
    · exact ⟨⟨htT.symm ▸ hTA, ht.2⟩, fun he => he.2 htT⟩
    · exact ⟨(D.retained ⟨htJ, ht.2⟩).1, fun he => (D.retained ⟨htJ, ht.2⟩).2 he.1⟩
  defined := window_defined C T hTA hI hsub D
  coupling := window_coupling C T hTA hI hsub D
  isCoupling := window_coupling_law C T hTA hI hsub D
  volume_le := (measure_mono sdiff_subset).trans D.volume_le
  kernel_cost_le s t hst := by
    classical
    let C' := C.insertPoint T subset_rfl hTA hI hsub
    let ss : C'.commonTimes i j :=
      ⟨s, (window_defined C T hTA hI hsub D s.2).1.1,
        (window_defined C T hTA hI hsub D s.2).2.1⟩
    let tt : C'.commonTimes i j :=
      ⟨t, (window_defined C T hTA hI hsub D t.2).1.1,
        (window_defined C T hTA hI hsub D t.2).2.1⟩
    change ∫⁻ p, C'.kernelTransportCost i j ss tt hst p
      ∂window_coupling C T hTA hI hsub D t ≤ ENNReal.ofReal r
    by_cases hsT : (s : ℝ) = T
    · refine (lintegral_congr fun p => C.insertPoint_kernelTransportCost_of_eq
        T subset_rfl hTA hI hsub i j ss tt hst hsT p).trans_le ?_
      rw [lintegral_zero]
      exact zero_le
    let s' : ((A ∩ W) \ D.exceptional : Set ℝ) := ⟨s, s.2.1, fun he => s.2.2 ⟨he, hsT⟩⟩
    by_cases htT : (t : ℝ) = T
    · have hcost : ∀ p, C'.kernelTransportCost i j ss tt hst p ≤ ENNReal.ofReal r := by
        intro p
        let : Subsingleton ((F i).Slice (C'.leftTime i j tt)) := by
          have := hsub i
          exact subsingleton_slice_of_eq (F i) (t := ⟨T, hI i⟩) (Subtype.ext htT)
        let : Subsingleton ((F j).Slice (C'.rightTime i j tt)) := by
          have := hsub j
          exact subsingleton_slice_of_eq (F j) (t := ⟨T, hI j⟩) (Subtype.ext htT)
        have hμ : (F i).kernelProbability (C'.leftTime i j ss)
            (C'.leftTime i j tt) hst p.1 = μ.probability (C'.leftTime i j ss) :=
          Subtype.ext (μ.probability_eq_kernel_of_subsingleton _ p.1 _ hst).symm
        have hν : (F j).kernelProbability (C'.rightTime i j ss)
            (C'.rightTime i j tt) hst p.2 = ν.probability (C'.rightTime i j ss) :=
          Subtype.ext (ν.probability_eq_kernel_of_subsingleton _ p.2 _ hst).symm
        unfold kernelTransportCost
        rw [hμ, hν]
        refine (wassersteinOnePrimal_le_lintegral_kernelTransportCost C' i j μ ν ss ss
          le_rfl (D.isCoupling s')).trans ?_
        exact (lintegral_congr fun q => C.insertPoint_kernelTransportCost_of_ne
          T subset_rfl hTA hI hsub i j ss ss le_rfl hsT hsT q).trans_le
            (D.kernel_cost_le s' s' le_rfl)
      have := (window_coupling_law C T hTA hI hsub D t).isProbabilityMeasure
      calc
        _ ≤ ∫⁻ _, ENNReal.ofReal r ∂window_coupling C T hTA hI hsub D t := lintegral_mono hcost
        _ = ENNReal.ofReal r := by rw [lintegral_const, measure_univ, mul_one]
    · let t' : ((A ∩ W) \ D.exceptional : Set ℝ) := ⟨t, t.2.1, fun he => t.2.2 ⟨he, htT⟩⟩
      have heq : window_coupling C T hTA hI hsub D t = D.coupling t' := by
        exact dite_eq_right htT
      rw [heq]
      exact (lintegral_congr fun p => C.insertPoint_kernelTransportCost_of_ne
        T subset_rfl hTA hI hsub i j ss tt hst hsT htT p).trans_le
          (D.kernel_cost_le s' t' hst)

private theorem window_distance_le :
    (newWindow (W := W) C T hTA hI hsub).fDistanceWithin i j μ ν ((insert T J) ∩ W) ≤
      (oldWindow (W := W) C).fDistanceWithin i j μ ν (J ∩ W) :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    (window_comparison C T hTA hI hsub D)
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open Bamler.MetricFlow.Correspondence
/-- Retain a common singleton time by inserting its common ambient point,
preserving convergence on every compact time interval. -/
theorem ConvergesWithinOnCompacts.insertPoint {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u}
    (I o)) {A J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (T : ℝ) (hTA : T ∈ A) (hI : ∀ o, T ∈ (P o).times)
    (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, hI o⟩))
    (h : ConvergesWithinOnCompacts P C J) :
    ConvergesWithinOnCompacts P (C.insertPoint T subset_rfl hTA hI hsub) (insert T J) := by
  apply (convergesWithinOnCompacts_iff _ _ _).mpr
  intro a b hab
  refine ⟨(h a b hab).1, (h a b hab).2.1.mono (fun _ hk => hk.1), ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h a b hab).2.2
    (fun _ => bot_le) (fun _ => window_distance_le C T hTA hI hsub)
end Bamler.MetricFlowPair

private theorem same_cross_cost
    {X Y Z Z' : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z] [MetricSpace Z']
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Z'] [BorelSpace Z']
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {f : X → Z} {g : Y → Z} {f' : X → Z'} {g' : Y → Z'}
    (hf : Isometry f) (hg : Isometry g) (hf' : Isometry f') (hg' : Isometry g')
    (he : ∀ x y, edist (f' x) (g' y) = edist (f x) (g y)) :
    wassersteinOnePrimal (μ.map f') (ν.map g') = wassersteinOnePrimal (μ.map f) (ν.map g) := by
  apply le_antisymm
  · obtain ⟨q, hq, hcost⟩ := exists_isCoupling_lintegral_edist_eq_of_isometry μ ν hf hg
    exact (wassersteinOnePrimal_map_le_coupling_cost μ ν hq hf' hg').trans_eq
      ((lintegral_congr fun p : X × Y => he p.1 p.2).trans hcost)
  · obtain ⟨q, hq, hcost⟩ := exists_isCoupling_lintegral_edist_eq_of_isometry μ ν hf' hg'
    exact (wassersteinOnePrimal_map_le_coupling_cost μ ν hq hf hg).trans_eq
      ((lintegral_congr fun p : X × Y => (he p.1 p.2).symm).trans hcost)

namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A) (T : ℝ) (hTA : T ∈ A)
  (hI : ∀ i, T ∈ I i) (hsub : ∀ i, Subsingleton ((F i).Slice ⟨T, hI i⟩))

/-- Away from the inserted singleton time, the actual embedded transport
cost of arbitrary probabilities equals its original value. -/
theorem insertPoint_wassersteinOnePrimal_eq_of_ne (i j : ι)
    (s : C.commonTimes i j) (hs : (s : ℝ) ≠ T)
    (μ : ProbabilityMeasure ((F i).Slice (C.leftTime i j s)))
    (ν : ProbabilityMeasure ((F j).Slice (C.rightTime i j s))) :
    let C' := C.insertPoint T subset_rfl hTA hI hsub
    wassersteinOnePrimal
      (μ.map (C'.embedding i ⟨s, Or.inr s.2.1⟩))
      (ν.map (C'.embedding j ⟨s, Or.inr s.2.2⟩)) =
    wassersteinOnePrimal
      (μ.map (C.embedding i ⟨s, s.2.1⟩))
      (ν.map (C.embedding j ⟨s, s.2.2⟩)) := by
  intro C'
  apply same_cross_cost μ ν (C.isometry_embedding i _) (C.isometry_embedding j _)
    (C'.isometry_embedding i _) (C'.isometry_embedding j _)
  intro x y
  let s' : C'.commonTimes i j := ⟨s, Or.inr s.2.1, Or.inr s.2.2⟩
  have h := C.insertPoint_kernelTransportCost_of_ne T subset_rfl hTA hI hsub
    i j s' s' le_rfl hs hs (x, y)
  rw [C'.kernelTransportCost_self, C.kernelTransportCost_self] at h
  exact h
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A W J : Set ℝ}
  (C : Correspondence.{u, v} F A) (T : ℝ) (hTA : T ∈ A)
  (hI : ∀ o, T ∈ I o) (hsub : ∀ o, Subsingleton ((F o).Slice ⟨T, hI o⟩))

private theorem inserted_conjugate_window (hTW : T ∉ W)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow)
    (h : ConjugateFlowConvergesWithin
      (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)) S hS μ J) :
    ConjugateFlowConvergesWithin
      ((C.insertPoint T subset_rfl hTA hI hsub).restrictTime
        (inter_subset_left : A ∩ W ⊆ A)) S hS μ J := by
  obtain ⟨hJ, hJn, E, hE, hdomains, hvol, hcost⟩ := h
  refine ⟨hJ, hJn, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hdomains] with k hk
    refine ⟨hk.1, hk.2.1, ?_⟩
    intro t ht
    have hct := hk.2.2 ht
    exact ⟨⟨Or.inr hct.1.1, hct.1.2⟩, ⟨Or.inr hct.2.1, hct.2.2⟩⟩
  · intro ε hε
    filter_upwards [hcost ε hε] with k hk t hkt h0t hct htE
    have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
    have hold : t ∈ (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)).commonTimes
        (some k) none :=
      ⟨⟨hct.1.1.resolve_left htT, hct.1.2⟩, ⟨hct.2.1.resolve_left htT, hct.2.2⟩⟩
    have heq := insertPoint_wassersteinOnePrimal_eq_of_ne C T hTA hI hsub (some k) none
      ⟨t, hold.1.1, hold.2.1⟩ htT ((μ (some k)).probability ⟨t, hkt⟩)
      ((μ none).probability ⟨t, h0t⟩)
    exact heq.trans_le (hk t hkt h0t hold htE)

/-- The actual singleton-time correspondence modification preserves point
convergence whose limiting time is strictly before the inserted time. -/
theorem PointConvergesWithin.insertPoint_of_lt (t : ∀ o, I o) (x : ∀ o, (F o).Slice (t o))
    (ht : (t none : ℝ) < T) (h : C.PointConvergesWithin t x J) :
    (C.insertPoint T subset_rfl hTA hI hsub).PointConvergesWithin t x (insert T J) := by
  refine ⟨h.1, ?_⟩
  intro a b hab
  have hTW : T ∉ Icc a b := by
    intro hT
    exact (lt_irrefl T) ((hab hT).2.trans ht)
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim (hTW hzw)
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]
  exact inserted_conjugate_window C T hTA hI hsub hTW _ _ _ (h.2 a b hab)

private theorem original_conjugate_window (hTW : T ∉ W)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow)
    (h : ConjugateFlowConvergesWithin
      ((C.insertPoint T subset_rfl hTA hI hsub).restrictTime
        (inter_subset_left : A ∩ W ⊆ A)) S hS μ J) :
    ConjugateFlowConvergesWithin
      (C.restrictTime (inter_subset_left : A ∩ W ⊆ A)) S hS μ J := by
  obtain ⟨hJ, hJn, E, hE, hdomains, hvol, hcost⟩ := h
  refine ⟨hJ, hJn, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [hdomains] with k hk
    refine ⟨hk.1, hk.2.1, ?_⟩
    intro t ht
    have hct := hk.2.2 ht
    have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
    exact ⟨⟨hct.1.1.resolve_left htT, hct.1.2⟩,
      ⟨hct.2.1.resolve_left htT, hct.2.2⟩⟩
  · intro ε hε
    filter_upwards [hcost ε hε] with k hk t hkt h0t hct htE
    have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
    have hnew : t ∈ ((C.insertPoint T subset_rfl hTA hI hsub).restrictTime
        (inter_subset_left : A ∩ W ⊆ A)).commonTimes (some k) none :=
      ⟨⟨Or.inr hct.1.1, hct.1.2⟩, ⟨Or.inr hct.2.1, hct.2.2⟩⟩
    have heq := insertPoint_wassersteinOnePrimal_eq_of_ne C T hTA hI hsub (some k) none
      ⟨t, hct.1.1, hct.2.1⟩ htT ((μ (some k)).probability ⟨t, hkt⟩)
      ((μ none).probability ⟨t, h0t⟩)
    exact heq.symm.trans_le (hk t hkt h0t hnew htE)

/-- Inserting a common singleton time preserves and reflects point convergence
when the limiting point time is no later: all test windows lie strictly before it. -/
theorem pointConvergesWithin_insertPoint_iff_of_le (t : ∀ o, I o)
    (x : ∀ o, (F o).Slice (t o)) (ht : (t none : ℝ) ≤ T) :
    (C.insertPoint T subset_rfl hTA hI hsub).PointConvergesWithin t x (insert T J) ↔
      C.PointConvergesWithin t x J := by
  unfold PointConvergesWithin MeasureConvergesWithin ConjugateFlowConvergesWithinOnCompacts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  have hTW : T ∉ Icc a b := by
    intro hT
    exact (lt_irrefl T) ((hab hT).2.trans_le ht)
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim (hTW hzw)
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]
  exact ⟨original_conjugate_window C T hTA hI hsub hTW _ _ _,
    inserted_conjugate_window C T hTA hI hsub hTW _ _ _⟩
end Bamler.MetricFlow.Correspondence
