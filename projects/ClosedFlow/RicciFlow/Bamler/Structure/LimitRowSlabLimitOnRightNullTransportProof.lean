/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnPoleOriginalDataSplit
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnPoleRadiusProof
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnCompareSplit
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnFamilySplit
import RicciFlow.Bamler.Structure.LimitRowPoleOriginalAssemblyProof

/-! # (D2) proved: transport of correspondences along right-null flow isometries

Bamler II, arXiv 2008.09298v2, Definitions 3.7, 5.4–5.5, 6.7, 6.10; used for Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit` (l.4471–4480).

`rightNullTransport` proves the child (D2) `RightNullTransportStatement` of
`LimitRowSlabLimitOnPoleOriginalDataSplit.lean`.

* **Construction.** `Correspondence.transportRightNull` is `transportAEFlowIsometry` for
  `RightNullFlowIsometry` (no `null_left`): the same ambient slices, embedding times
  `C.times i ∩ (e i).times`, embeddings `C.embedding i ∘ (e i).iso.slice`. The limit is kept by
  the identity (`RightNullFlowIsometry.refl`).
* **Distances.** The comparison transport `transportRightNullComparison` is
  `transportAEComparison` verbatim; its null-time absorption uses `null_right` only.
* **Points.** `pointConvergesWithin_of_transportRightNull` is
  `thm1528Pole_pointConvergesWithin_of_transport` with the set equalities `S o = I o` replaced by
  `S none = I none`, `I (some k) ⊆ S (some k)` and `I none ⊆ I (some k)`.
* **Glue.** (W3a-D) over (D3) alone (`limitRowSlabLimitOnPoleOriginalData_of_assembly`, with
  (D1) `limitRowFullRowSource` and (D2) `rightNullTransport`); (W) over (D3) and (Fam)
  (`limitRowSlabLimitOnStarCover_of_assembly_family`, with (Cmp) `limitRowSlabLimitOnCompare`) and
  over (D3) and (Fam-T) (`limitRowSlabLimitOnStarCover_of_assembly_familyTendsto`). With (D3)
  `limitRowPoleOriginalAssembly` (J367): (W3a-D) unconditional
  (`limitRowSlabLimitOnPoleOriginalData`), (W) over (Fam) alone
  (`limitRowSlabLimitOnStarCover_of_family`) and over (Fam-T) alone
  (`limitRowSlabLimitOnStarCover_of_familyTendsto`).

No route through hstar, `NashTransferCoreStatement'` or its consumers, `NashRowOriginalRadius*`
or `Lem_tdrrm`(g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow
open scoped ENNReal Topology

universe u v w

namespace RicciFlow.Bamler.Structure

/-! ## The identity as a right-null flow isometry -/

/-- The identity of a metric flow as a right-null flow isometry. -/
def RightNullFlowIsometry.refl {I : Set ℝ} (F : MetricFlow.{u} I) : RightNullFlowIsometry F F where
  times := I
  subset_left := subset_rfl
  subset_right := subset_rfl
  null_right := by simp
  iso := FlowIsometry.refl _

/-- The identity carries every conjugate heat flow to itself. -/
theorem RightNullFlowIsometry.refl_map {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) :
    (RightNullFlowIsometry.refl F).iso.mapConjugateHeatFlow
        (μ.restrict _ (RightNullFlowIsometry.refl F).subset_left) =
      μ.restrict _ (RightNullFlowIsometry.refl F).subset_right := by
  apply MetricFlow.ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  refine (FlowIsometry.mapConjugateHeatFlow_probability _ _ t).trans ?_
  exact Measure.map_id

/-! ## The transported correspondence -/

namespace TransportRightNull

variable {ι : Type w} {I S : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {G : ∀ i, MetricFlow.{u} (S i)} {A : Set ℝ}

/-- Transport a correspondence backward along right-null flow isometries `G i → F i`: the same
ambient slices, the embedding times `C.times i ∩ (e i).times`, and the embeddings
`C.embedding i ∘ (e i).iso.slice` (as `Correspondence.transportAEFlowIsometry`). -/
def transport (C : Correspondence.{u, v} F A)
    (e : ∀ i, RightNullFlowIsometry (G i) (F i)) : Correspondence.{u, v} G A where
  Space := C.Space
  metric := C.metric
  times i := C.times i ∩ (e i).times
  subset_domain i _ ht := (e i).subset_left ht.2
  subset_ambient i _ ht := C.subset_ambient i ht.1
  embedding i t :=
    C.embedding i ⟨t, t.2.1⟩ ∘ (e i).iso.slice ⟨t, t.2.2⟩
  isometry_embedding i t :=
    (C.isometry_embedding i ⟨t, t.2.1⟩).comp ((e i).iso.slice _).isometry

variable (C : Correspondence.{u, v} F A) (e : ∀ i, RightNullFlowIsometry (G i) (F i))

/-- A common time of a restricted transported correspondence is a common time of the
restricted original correspondence. -/
theorem mem_commonTimes {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    {t : ℝ} (ht : t ∈ ((transport C e).restrictTime hBA).commonTimes i j) :
    t ∈ (C.restrictTime hBA).commonTimes i j :=
  ⟨⟨ht.1.1.1, ht.1.2⟩, ⟨ht.2.1.1, ht.2.2⟩⟩

/-- The transported kernel cost is the original kernel cost at the images of the points. -/
theorem kernelTransportCost_eq {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    (s t : ((transport C e).restrictTime hBA).commonTimes i j) (hst : s ≤ t)
    (p : (G i).Slice (((transport C e).restrictTime hBA).leftTime i j t) ×
      (G j).Slice (((transport C e).restrictTime hBA).rightTime i j t)) :
    ((transport C e).restrictTime hBA).kernelTransportCost i j s t hst p =
      (C.restrictTime hBA).kernelTransportCost i j
        ⟨s, mem_commonTimes C e hBA i j s.2⟩
        ⟨t, mem_commonTimes C e hBA i j t.2⟩ hst
        ((e i).iso.slice ⟨t, t.2.1.1.2⟩ p.1, (e j).iso.slice ⟨t, t.2.2.1.2⟩ p.2) := by
  apply congrArg₂ wassersteinOnePrimal
  · refine ((ProbabilityMeasure.map_map _ (C.measurable_embedding i ⟨s, s.2.1.1.1⟩)
      ((e i).iso.measurable_slice ⟨s, s.2.1.1.2⟩)).symm).trans ?_
    exact congrArg (fun q => q.map (C.embedding i ⟨s, s.2.1.1.1⟩))
      ((e i).iso.map_kernelProbability ⟨s, s.2.1.1.2⟩ ⟨t, t.2.1.1.2⟩ hst p.1)
  · refine ((ProbabilityMeasure.map_map _ (C.measurable_embedding j ⟨s, s.2.2.1.1⟩)
      ((e j).iso.measurable_slice ⟨s, s.2.2.1.2⟩)).symm).trans ?_
    exact congrArg (fun q => q.map (C.embedding j ⟨s, s.2.2.1.1⟩))
      ((e j).iso.map_kernelProbability ⟨s, s.2.2.1.2⟩ ⟨t, t.2.2.1.2⟩ hst p.2)

/-- A conjugate heat flow of `F i` compatible with one of `G i` through `e i` pulls back to it
along the inverse slice isometry at every common time. -/
theorem map_symm_probability (i : ι) (μ : (F i).ConjugateHeatFlow)
    (ν : (G i).ConjugateHeatFlow)
    (h : (e i).iso.mapConjugateHeatFlow (ν.restrict _ (e i).subset_left) =
      μ.restrict _ (e i).subset_right) {t : ℝ} (ht : t ∈ (e i).times) :
    ((μ.restrict _ (e i).subset_right).probability ⟨t, ht⟩ : Measure _).map
        ((e i).iso.slice ⟨t, ht⟩).symm =
      ((ν.restrict _ (e i).subset_left).probability ⟨t, ht⟩ : Measure _) := by
  have h' := congrArg (fun m : ((F i).restrict (e i).subset_right).ConjugateHeatFlow =>
    (m.probability ⟨t, ht⟩ : Measure (((F i).restrict (e i).subset_right).Slice ⟨t, ht⟩))) h
  simp only [FlowIsometry.mapConjugateHeatFlow_probability] at h'
  rw [← h', Measure.map_map ((e i).iso.slice ⟨t, ht⟩).symm.continuous.measurable
    ((e i).iso.measurable_slice ⟨t, ht⟩), IsometryEquiv.symm_comp_self, Measure.map_id]

/-- The times of a restricted original comparison missing from the restricted transported
correspondence are null: they lie outside `(e i).times` in `I i` or outside `(e j).times` in
`I j`, which are null by `null_right` alone. -/
theorem volume_diff_commonTimes {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    {X : Set ℝ} (hX : X ⊆ (C.restrictTime hBA).commonTimes i j) :
    volume (X \ ((transport C e).restrictTime hBA).commonTimes i j) = 0 := by
  refine measure_mono_null (t := (I i \ (e i).times) ∪ (I j \ (e j).times)) ?_
    (measure_union_null (e i).null_right (e j).null_right)
  intro t ht
  obtain ⟨⟨hCi, hBi⟩, ⟨hCj, _⟩⟩ := hX ht.1
  by_cases hi : t ∈ (e i).times
  · by_cases hj : t ∈ (e j).times
    · exact absurd ⟨⟨⟨hCi, hi⟩, hBi⟩, ⟨⟨hCj, hj⟩, hBi⟩⟩ ht.2
    · exact Or.inr ⟨C.subset_domain j hCj, hj⟩
  · exact Or.inl ⟨C.subset_domain i hCi, hi⟩

/-- **Null-time absorption** (as `Correspondence.transportAEComparison`). An admissible
comparison with empty retained set in a time restriction of `C` gives one at the same radius in
the same restriction of the transported correspondence, between compatible conjugate heat
flows. -/
def comparison {B : Set ℝ} (hBA : B ⊆ A) (i j : ι)
    (μi : (F i).ConjugateHeatFlow) (μj : (F j).ConjugateHeatFlow)
    (νi : (G i).ConjugateHeatFlow) (νj : (G j).ConjugateHeatFlow)
    (hi : (e i).iso.mapConjugateHeatFlow (νi.restrict _ (e i).subset_left) =
      μi.restrict _ (e i).subset_right)
    (hj : (e j).iso.mapConjugateHeatFlow (νj.restrict _ (e j).subset_left) =
      μj.restrict _ (e j).subset_right) {r : ℝ}
    (D : (C.restrictTime hBA).AdmissibleComparison i j μi μj ∅ r) :
    ((transport C e).restrictTime hBA).AdmissibleComparison i j νi νj ∅ r :=
  let C₁ := (transport C e).restrictTime hBA
  let N := (B \ D.exceptional) \ C₁.commonTimes i j
  have hN : volume N = 0 :=
    volume_diff_commonTimes C e hBA i j D.defined
  have hdef : B \ (D.exceptional ∪ N) ⊆ C₁.commonTimes i j := fun t ht => by
    by_contra h
    exact ht.2 (Or.inr ⟨⟨ht.1, fun h' => ht.2 (Or.inl h')⟩, h⟩)
  have h0 (t : (B \ (D.exceptional ∪ N) : Set ℝ)) : (t : ℝ) ∈ B \ D.exceptional :=
    ⟨t.2.1, fun h => t.2.2 (Or.inl h)⟩
  let f (t : (B \ (D.exceptional ∪ N) : Set ℝ)) :=
    Prod.map ((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm
      ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm
  have hf (t : (B \ (D.exceptional ∪ N) : Set ℝ)) : Measurable (f t) :=
    ((e i).iso.slice _).symm.continuous.measurable.prodMap
      ((e j).iso.slice _).symm.continuous.measurable
  { positive := D.positive
    exceptional := D.exceptional ∪ N
    measurable_exceptional := D.measurable_exceptional.union (NullMeasurableSet.of_null hN)
    exceptional_subset := union_subset D.exceptional_subset fun _ ht => ht.1.1
    retained := empty_subset _
    defined := hdef
    coupling := fun t => (D.coupling ⟨t, h0 t⟩).map (f t)
    isCoupling := fun t => by
      have h := (D.isCoupling ⟨t, h0 t⟩).map
        ((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm.continuous.measurable
        ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm.continuous.measurable
      exact (congrArg₂ (fun a b => ((D.coupling ⟨t, h0 t⟩).map (f t)).IsCoupling a b)
        (map_symm_probability e i μi νi hi (hdef t.2).1.1.2)
        (map_symm_probability e j μj νj hj (hdef t.2).2.1.2)).mp h
    volume_le := by
      refine (measure_union_le _ _).trans ?_
      rw [hN, add_zero]
      exact D.volume_le
    kernel_cost_le := fun s t hst => by
      calc
        _ = ∫⁻ p, C₁.kernelTransportCost i j ⟨s, hdef s.2⟩ ⟨t, hdef t.2⟩ hst (f t p)
            ∂D.coupling ⟨t, h0 t⟩ :=
          lintegral_map (C₁.measurable_kernelTransportCost i j _ _ hst) (hf t)
        _ = ∫⁻ p, (C.restrictTime hBA).kernelTransportCost i j
            (D.commonTime ⟨s, h0 s⟩) (D.commonTime ⟨t, h0 t⟩) hst p
            ∂D.coupling ⟨t, h0 t⟩ := by
          apply lintegral_congr
          intro p
          rcases p with ⟨x, y⟩
          exact (kernelTransportCost_eq C e hBA i j
              ⟨s, hdef s.2⟩ ⟨t, hdef t.2⟩ hst
              (((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).symm x,
                ((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).symm y)).trans
            (congrArg ((C.restrictTime hBA).kernelTransportCost i j
              (D.commonTime ⟨s, h0 s⟩) (D.commonTime ⟨t, h0 t⟩) hst)
              (Prod.ext (((e i).iso.slice ⟨t, (hdef t.2).1.1.2⟩).apply_symm_apply x)
                (((e j).iso.slice ⟨t, (hdef t.2).2.1.2⟩).apply_symm_apply y)))
        _ ≤ _ := D.kernel_cost_le ⟨s, h0 s⟩ ⟨t, h0 t⟩ hst }

/-- **Distances decrease** under right-null transport: the `𝔽`-distance with empty retained set
within a restriction of the transported correspondence is at most the one within the same
restriction of `C`, for compatible conjugate heat flows. -/
theorem fDistanceWithin_restrictTime_le {B : Set ℝ} (hBA : B ⊆ A)
    (i j : ι) (μi : (F i).ConjugateHeatFlow) (μj : (F j).ConjugateHeatFlow)
    (νi : (G i).ConjugateHeatFlow) (νj : (G j).ConjugateHeatFlow)
    (hi : (e i).iso.mapConjugateHeatFlow (νi.restrict _ (e i).subset_left) =
      μi.restrict _ (e i).subset_right)
    (hj : (e j).iso.mapConjugateHeatFlow (νj.restrict _ (e j).subset_left) =
      μj.restrict _ (e j).subset_right) :
    ((transport C e).restrictTime hBA).fDistanceWithin i j νi νj ∅ ≤
      (C.restrictTime hBA).fDistanceWithin i j μi μj ∅ :=
  Correspondence.le_fDistanceWithin fun _ D => Correspondence.fDistanceWithin_le_of_comparison
    (comparison C e hBA i j μi μj νi νj hi hj D)

end TransportRightNull

/-! ## Point convergence under right-null transport -/

/-- The backward kernel of an image point, pushed into an ambient slice, is the pushforward of
the backward kernel of the point along the slice isometry (as
`thm1528Pole_map_kernel_aeImage`). -/
theorem rightNull_map_kernel_image {I₁ I₂ : Set ℝ} {G : MetricFlow.{u} I₁}
    {F : MetricFlow.{u} I₂} (e : RightNullFlowIsometry G F) (X : G.SpaceTime)
    (hX : (X.time : ℝ) ∈ e.times) (w : F.SpaceTime) (hw : w = e.image X hX)
    {t : ℝ} (ht : t ∈ e.times) {Z : Type*} [MeasurableSpace Z]
    (emb : F.Slice ⟨t, e.subset_right ht⟩ → Z) (hemb : Measurable emb)
    (h₁ : (⟨t, e.subset_left ht⟩ : I₁) ≤ X.time)
    (h₂ : (⟨t, e.subset_right ht⟩ : I₂) ≤ w.time) :
    (F.kernelProbability ⟨t, e.subset_right ht⟩ w.time h₂ w.point).map emb =
      (G.kernelProbability ⟨t, e.subset_left ht⟩ X.time h₁ X.point).map
        (emb ∘ e.iso.slice ⟨t, ht⟩) := by
  subst hw
  exact (congrArg (fun m => ProbabilityMeasure.map m emb)
    (e.iso.map_kernelProbability ⟨t, ht⟩ ⟨X.time, hX⟩ h₁ X.point).symm).trans
    (ProbabilityMeasure.map_map _ hemb (e.iso.measurable_slice ⟨t, ht⟩))

/-- **Point convergence pulled back along right-null flow isometries.** Points converging
within the transported correspondence have images (at common times, eventually) converging
within `C`, provided `S none = I none`, `I (some k) ⊆ S (some k)` and `I none ⊆ I (some k)`.
The exceptional sets are unchanged. -/
theorem pointConvergesWithin_of_transportRightNull
    {I S : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {G : ∀ o, MetricFlow.{u} (S o)}
    {A : Set ℝ} (C : Correspondence.{u, v} F A) (e : ∀ o, RightNullFlowIsometry (G o) (F o))
    (hS0 : S none = I none) (hIS : ∀ k, I (some k) ⊆ S (some k))
    (hII : ∀ k, I none ⊆ I (some k)) (T : ∀ o, S o) (x : ∀ o, (G o).Slice (T o)) {J : Set ℝ}
    (hx : (TransportRightNull.transport C e).PointConvergesWithin T x J)
    (y : ∀ o, (F o).SpaceTime)
    (h0 : ∃ h : (T none : ℝ) ∈ (e none).times, y none = (e none).image ⟨T none, x none⟩ h)
    (he : ∀ᶠ k in atTop, ∃ h : (T (some k) : ℝ) ∈ (e (some k)).times,
      y (some k) = (e (some k)).image ⟨T (some k), x (some k)⟩ h) :
    C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) J := by
  obtain ⟨hT, hc⟩ :=
    ((TransportRightNull.transport C e).pointConvergesWithin_iff T x J).mp hx
  obtain ⟨h0e, hy0⟩ := h0
  have ht0 : ((y none).time : ℝ) = T none := by rw [hy0]; rfl
  have hte : ∀ᶠ k in atTop, ((y (some k)).time : ℝ) = T (some k) :=
    he.mono fun k ⟨_, hk⟩ => by rw [hk]; rfl
  have hmem : ∀ s, s ∈ S none ↔ s ∈ I none := fun s => by rw [hS0]
  have hS0' : I none ∩ Iio ((y none).time : ℝ) = S none ∩ Iio (T none : ℝ) := by
    ext s
    simp only [mem_inter_iff, mem_Iio, ht0, hmem]
  have hSn : ∀ᶠ k in atTop,
      I (some k) ∩ Iio ((y (some k)).time : ℝ) ⊆ S (some k) ∩ Iio (T (some k) : ℝ) :=
    hte.mono fun k hk => by rw [hk]; exact inter_subset_inter_left _ (hIS k)
  apply (C.pointConvergesWithin_iff _ _ J).mpr
  refine ⟨?_, fun a b hab => ?_⟩
  · rw [ht0]
    exact hT.congr' (hte.mono fun k hk => hk.symm)
  have hab' : Icc a b ⊆ S none ∩ Iio (T none : ℝ) := by rw [← hS0']; exact hab
  obtain ⟨-, heJ, E, hE, hgood, hvol, hw⟩ := hc a b hab'
  -- membership in the source truncation from the limit truncation and `S`-side bound
  have hup : ∀ k, ((y (some k)).time : ℝ) = T (some k) → ∀ t,
      t ∈ I none → t ∈ S (some k) ∩ Iio (T (some k) : ℝ) →
      t ∈ I (some k) ∩ Iio ((y (some k)).time : ℝ) := fun k hk t h1 h2 =>
    ⟨hII k h1, by rw [hk]; exact h2.2⟩
  refine ⟨inter_subset_right.trans hab, ?_, E, hE, ?_, hvol, ?_⟩
  · filter_upwards [heJ, hte] with k hk hk'
    intro t ht
    exact hup k hk' t (hab ht.2).1 (hk ht)
  · filter_upwards [hgood, hSn, hte] with k hk hsk hk'
    obtain ⟨h1, h2, h3⟩ := hk
    have hP0 : ∀ t, t ∈ I none ∩ Iio ((y none).time : ℝ) ↔ t ∈ S none ∩ Iio (T none : ℝ) :=
      fun t => by rw [hS0']
    refine ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩
    · have h := h1 ⟨ht.1, (hP0 t).1 ht.2⟩
      exact ⟨⟨hup k hk' t ht.2.1 h.1.1, h.1.2⟩, h.2⟩
    · ext t
      constructor
      · intro ht
        have h : t ∈ (S (some k) ∩ Iio (T (some k) : ℝ) ∩ (A ∩ Icc a b)) \ E k :=
          ⟨⟨hsk ht.1.1, ht.1.2⟩, ht.2⟩
        rw [h2] at h
        exact ⟨⟨(hP0 t).2 h.1.1, h.1.2⟩, h.2⟩
      · intro ht
        have h : t ∈ (S none ∩ Iio (T none : ℝ) ∩ (A ∩ Icc a b)) \ E k :=
          ⟨⟨(hP0 t).1 ht.1.1, ht.1.2⟩, ht.2⟩
        rw [← h2] at h
        exact ⟨⟨hup k hk' t ht.1.1.1 h.1.1, h.1.2⟩, h.2⟩
    · exact TransportRightNull.mem_commonTimes C e _ _ _
        (h3 ⟨⟨(hP0 t).1 ht.1.1, ht.1.2⟩, ht.2⟩)
  · intro ε hε
    filter_upwards [hw ε hε, hgood, hSn, he] with k hk hg hsk hek
    intro t htn ht0' hct htE
    obtain ⟨hke, hyk⟩ := hek
    have htn' : t ∈ S (some k) ∩ Iio (T (some k) : ℝ) := hsk htn
    have ht0'' : t ∈ S none ∩ Iio (T none : ℝ) := by rw [← hS0']; exact ht0'
    have hct' := hg.2.2 ⟨⟨ht0'', hct.2.2⟩, htE⟩
    refine (congrArg₂ ProbabilityMeasure.wassersteinOnePrimal ?_ ?_).trans_le
      (hk t htn' ht0'' hct' htE)
    · exact rightNull_map_kernel_image (e (some k)) ⟨T (some k), x (some k)⟩ hke
        (y (some k)) hyk hct'.1.1.2 _ ((C.restrictTime _).measurable_embedding _ _) _ _
    · exact rightNull_map_kernel_image (e none) ⟨T none, x none⟩ h0e
        (y none) hy0 hct'.2.1.2 _ ((C.restrictTime _).measurable_embedding _ _) _ _

/-! ## (D2) proved -/

/-- The right-null isometries of the family `F none, G 0, G 1, …` onto `F`: the identity at
the limit and `e i` at the sources. -/
def rightNullSourceIso {I : Option ℕ → Set ℝ} (F : ∀ o, MetricFlow.{u} (I o))
    {S : ℕ → Set ℝ} (G : ∀ i, MetricFlow.{u} (S i))
    (e : ∀ i, RightNullFlowIsometry (G i) (F (some i))) :
    ∀ o, RightNullFlowIsometry (rightNullSourceFamily F G o) (F o)
  | none => RightNullFlowIsometry.refl (F none)
  | some i => e i

/-- **(D2) `RightNullTransportStatement` proved.** Transport `C` along the identity at the limit
and `e i` at the sources: distances decrease
(`TransportRightNull.fDistanceWithin_restrictTime_le`, null-time absorption by `null_right`),
and point convergence pulls back under `I_∞ ⊆ I_i ⊆ S_i`
(`pointConvergesWithin_of_transportRightNull`). -/
theorem rightNullTransport : RightNullTransportStatement := by
  intro I F A C S G e A' hA hIS hII
  subst hA
  refine ⟨TransportRightNull.transport C (rightNullSourceIso F G e),
    fun μ ν hcomp a b h => ?_, fun T x J hx y h0 he => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    exact TransportRightNull.fDistanceWithin_restrictTime_le C (rightNullSourceIso F G e) _
      (some k) none (μ (some k)) (μ none) (ν k) (μ none) (hcomp k)
      (RightNullFlowIsometry.refl_map (F none) (μ none))
  · exact pointConvergesWithin_of_transportRightNull C (rightNullSourceIso F G e) rfl hIS hII
      T x hx y ⟨(T none).2, h0⟩ he

/-! ## (W3a-D) and (W) over the remaining children -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(W3a-D) over (D3) alone**: (D1) `limitRowFullRowSource` and (D2) `rightNullTransport` are
proved. -/
theorem limitRowSlabLimitOnPoleOriginalData_of_assembly
    (h3 : LimitRowPoleOriginalAssemblyStatement E) :
    LimitRowSlabLimitOnPoleOriginalDataStatement E :=
  limitRowSlabLimitOnPoleOriginalData_of_children limitRowFullRowSource rightNullTransport h3

/-- **(W) over (D3) and (Fam)**: (W3a-D) by `limitRowSlabLimitOnPoleOriginalData_of_assembly`,
(Cmp) proved (`limitRowSlabLimitOnCompare`). -/
theorem limitRowSlabLimitOnStarCover_of_assembly_family
    (h3 : ∀ n : ℕ, LimitRowPoleOriginalAssemblyStatement (EuclideanSpace ℝ (Fin n)))
    (hfam : ∀ n : ℕ, LimitRowSlabLimitOnFamilyExtensionStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_originalData_compare_family
    (fun n => limitRowSlabLimitOnPoleOriginalData_of_assembly (h3 n))
    (fun _ => limitRowSlabLimitOnCompare) hfam

/-- **(W) over (D3) and (Fam-T)**: (Fam) by `limitRowSlabLimitOnFamilyExtension_of_tendsto`. -/
theorem limitRowSlabLimitOnStarCover_of_assembly_familyTendsto
    (h3 : ∀ n : ℕ, LimitRowPoleOriginalAssemblyStatement (EuclideanSpace ℝ (Fin n)))
    (htd : ∀ n : ℕ, LimitRowSlabLimitOnFamilyTendstoStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_assembly_family h3
    (fun n => limitRowSlabLimitOnFamilyExtension_of_tendsto (htd n))

/-- **(W3a-D) `LimitRowSlabLimitOnPoleOriginalDataStatement E` proved**: (D2) here, (D1) and (D3)
proved (`limitRowSlabLimitOnPoleOriginalData_of_rightNullTransport`). -/
theorem limitRowSlabLimitOnPoleOriginalData : LimitRowSlabLimitOnPoleOriginalDataStatement E :=
  limitRowSlabLimitOnPoleOriginalData_of_rightNullTransport rightNullTransport

/-- **(W) over (Fam) alone**: (W3a-D) and (Cmp) proved. -/
theorem limitRowSlabLimitOnStarCover_of_family
    (hfam : ∀ n : ℕ, LimitRowSlabLimitOnFamilyExtensionStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_originalData_compare_family
    (fun _ => limitRowSlabLimitOnPoleOriginalData) (fun _ => limitRowSlabLimitOnCompare) hfam

/-- **(W) over (Fam-T) alone**: (Fam) by `limitRowSlabLimitOnFamilyExtension_of_tendsto`. -/
theorem limitRowSlabLimitOnStarCover_of_familyTendsto
    (htd : ∀ n : ℕ, LimitRowSlabLimitOnFamilyTendstoStatement (EuclideanSpace ℝ (Fin n))) :
    LimitRowSlabLimitOnStarCoverStatement :=
  limitRowSlabLimitOnStarCover_of_family
    (fun n => limitRowSlabLimitOnFamilyExtension_of_tendsto (htd n))

end RicciFlow.Bamler.Structure
