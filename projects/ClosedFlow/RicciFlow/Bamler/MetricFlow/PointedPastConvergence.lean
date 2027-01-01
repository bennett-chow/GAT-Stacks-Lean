/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
/-! # Comparisons of pointed past pairs from comparisons of kernel flows
Journal Section 6.8 (the argument before Theorem 6.24). Theorem 6.18 compares the backward
kernels `ν_{xᵢ}` of points `xᵢ` as conjugate heat flows on the open pasts of the ORIGINAL flows,
inside a correspondence of these flows. The pairs `(𝒳ⁱ_{≤ t∞}, ν_{xᵢ})` of journal Definition 6.22
are the pointed past pairs `MetricFlow.pointedPastPair`, whose slices are the intrinsic supports.

The support transport turns an admissible comparison of the kernel flows, in a correspondence of
the original flows on their open pasts, into an admissible comparison with the same radius and
exceptional set of the two pointed past pairs, restricted to a common window: every support slice
is included in the original slice and then embedded, the kernel costs are the original ones
(the support flow has the original backward kernels), and every coupling is pulled back to the
product of the supports, which carries it entirely because its marginals are the original
kernels. A null part of the window outside the ambient time set of the comparison becomes
exceptional.

The transport is stated for the pointed past pairs over any conull enlargements of the time
domains (`MetricFlow.pointedPastPairIn`), so that it applies to the pairs of the past of points
of metric flow pairs, over the closed pasts of their ORIGINAL AMBIENT time sets
(`MetricFlowPair.pointedPast`); windows then need only lie in the ambient time sets.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section

namespace MeasureTheory.Measure

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y'] {f : X' → X} {g : Y' → Y}

/-- A coupling whose marginals are pushforwards along measurable embeddings pulls back to a
coupling of the original measures. -/
theorem isCoupling_comap_prodMap (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    {q : Measure (X × Y)} {μ : Measure X'} {ν : Measure Y'}
    (hq : q.IsCoupling (μ.map f) (ν.map g)) : (q.comap (Prod.map f g)).IsCoupling μ ν := by
  have hfg := hf.prodMap hg
  have h₁ : ∀ᵐ p ∂q, p.1 ∈ range f := by
    rw [ae_iff]
    have hm : MeasurableSet (range f)ᶜ := hf.measurableSet_range.compl
    have := congrArg (fun m : Measure X => m (range f)ᶜ) hq.fst_eq
    simp only [Measure.fst, Measure.map_apply measurable_fst hm, hf.map_apply,
      preimage_compl, preimage_range, compl_univ, measure_empty] at this
    exact this
  have h₂ : ∀ᵐ p ∂q, p.2 ∈ range g := by
    rw [ae_iff]
    have hm : MeasurableSet (range g)ᶜ := hg.measurableSet_range.compl
    have := congrArg (fun m : Measure Y => m (range g)ᶜ) hq.snd_eq
    simp only [Measure.snd, Measure.map_apply measurable_snd hm, hg.map_apply,
      preimage_compl, preimage_range, compl_univ, measure_empty] at this
    exact this
  have hmap : (q.comap (Prod.map f g)).map (Prod.map f g) = q := by
    rw [hfg.map_comap, range_prodMap]
    exact Measure.restrict_eq_self_of_ae_mem (h₁.and h₂)
  constructor
  · apply hf.map_injective
    calc ((q.comap (Prod.map f g)).map Prod.fst).map f
        = (q.comap (Prod.map f g)).map (Prod.fst ∘ Prod.map f g) :=
          Measure.map_map hf.measurable measurable_fst
      _ = ((q.comap (Prod.map f g)).map (Prod.map f g)).map Prod.fst :=
          (Measure.map_map measurable_fst hfg.measurable).symm
      _ = μ.map f := by rw [hmap]; exact hq.fst_eq
  · apply hg.map_injective
    calc ((q.comap (Prod.map f g)).map Prod.snd).map g
        = (q.comap (Prod.map f g)).map (Prod.snd ∘ Prod.map f g) :=
          Measure.map_map hg.measurable measurable_snd
      _ = ((q.comap (Prod.map f g)).map (Prod.map f g)).map Prod.snd :=
          (Measure.map_map measurable_snd hfg.measurable).symm
      _ = ν.map g := by rw [hmap]; exact hq.snd_eq

/-- Integrating a cost composed with a product of measurable embeddings against the pulled back
measure cannot exceed integrating the cost against the original measure. -/
theorem lintegral_comp_prodMap_comap_le (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (q : Measure (X × Y)) (c : X × Y → ℝ≥0∞) :
    ∫⁻ p, c (Prod.map f g p) ∂(q.comap (Prod.map f g)) ≤ ∫⁻ p, c p ∂q := by
  rw [← (hf.prodMap hg).lintegral_map, (hf.prodMap hg).map_comap]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

end MeasureTheory.Measure

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The support flow has the original backward kernels, as probability measures composed with
any measurable map of the original slice. -/
theorem map_supportFlow_kernelProbability {Z : Type*} [MeasurableSpace Z] (s t : I) (hst : s ≤ t)
    (y : F.supportFlow.Slice t) {e : F.Slice s → Z} (he : Measurable e) :
    (F.supportFlow.kernelProbability s t hst y).map (fun z => e z.val) =
      (F.kernelProbability s t hst y.val).map e := by
  apply Subtype.ext
  change (F.supportFlow.kernel s t hst y).map (e ∘ Subtype.val) = (F.kernel s t hst y.val).map e
  have h := Measure.map_map he (F.supportFlow_measurableEmbedding s).measurable
    (μ := F.supportFlow.kernel s t hst y)
  exact h.symm.trans (congrArg (Measure.map e) (F.supportFlow_map_kernel s t hst y))

end Bamler.MetricFlow

namespace Bamler.MetricFlow.Correspondence

section Subwindow

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ k, MetricFlow.{u} (I k)} {A W : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι} {μ : (F i).ConjugateHeatFlow}
  {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}

/-- Restrict an actual comparison to a measurable subset of the ambient time set, read as the
new ambient time set. The exceptional set is its part in the subset, the retained set is cut by
the subset, and every coupling is unchanged. -/
def AdmissibleComparison.restrictSubset (D : C.AdmissibleComparison i j μ ν J r) (hWA : W ⊆ A)
    (hW : NullMeasurableSet W volume) :
    (C.restrictTime hWA).AdmissibleComparison i j μ ν (J ∩ W) r where
  positive := D.positive
  exceptional := D.exceptional ∩ W
  measurable_exceptional := D.measurable_exceptional.inter hW
  exceptional_subset _ ht := ht.2
  retained _ ht := ⟨ht.2, fun h => (D.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional := ⟨hWA ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1⟩, ⟨(D.defined hgood).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hWA s.2.1, fun he => s.2.2 ⟨he, s.2.1⟩⟩ ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩ hst

/-- Change the ambient time set of an actual comparison to a measurable set `W` that differs
from the original ambient time set only by a null set of new times: enlarge the ambient time set
by empty fibers, then restrict it to `W`. The exceptional set gains exactly the new times, the
retained set is cut by `W`, and the radius and couplings are unchanged. -/
def AdmissibleComparison.toWindow (D : C.AdmissibleComparison i j μ ν J r)
    (hW : NullMeasurableSet W volume) (hnull : volume (W \ A) = 0) :
    ((C.extendAmbient (subset_union_left : A ⊆ A ∪ W)).restrictTime
      (subset_union_right : W ⊆ A ∪ W)).AdmissibleComparison i j μ ν (J ∩ W) r :=
  (D.extendAmbientConull subset_union_left (by rwa [union_sdiff_left])).restrictSubset
    subset_union_right hW

end Subwindow

section Support

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ k, MetricFlow.{u} (I k)} {t₀ : ∀ k, I k}
  (x : ∀ k, (F k).Slice (t₀ k)) {W : Set ℝ} {K : ι → Set ℝ} (hIK : ∀ k, I k ⊆ K k)
  (hK : ∀ k, volume (K k \ I k) = 0)

/-- The support transport of a correspondence of the original flows on the open pasts of the
base times, over a window `W`: the binary correspondence of the pointed past pairs of two of the
points over conull enlargements `K` of the time domains, restricted to `W`, with the same ambient
slices, the same embedding times, and each support slice embedded through its inclusion in the
original slice. -/
def pastSupportBinaryIn (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) W) (i j : ι)
    (h₁ : W ⊆ K i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ K j ∩ Iic (t₀ j : ℝ)) :
    MetricFlowPair.BinaryCorrespondence.{u, v}
      (((F i).pointedPastPairIn (hIK i) (hK i) (t₀ i) (x i)).restrict h₁)
      (((F j).pointedPastPairIn (hIK j) (hK j) (t₀ j) (x j)).restrict h₂) where
  Space := C.Space
  metric := C.metric
  times b := C.times (cond b j i)
  subset_domain b := by
    cases b <;> exact fun t ht => ⟨C.subset_ambient _ ht, C.subset_domain _ ht⟩
  subset_ambient _ := C.subset_ambient _
  embedding b := by
    cases b
    · exact fun t y => C.embedding i t (Subtype.val y)
    · exact fun t y => C.embedding j t (Subtype.val y)
  isometry_embedding b := by
    cases b
    · exact fun t => (C.isometry_embedding i t).comp ((F i).supportFlow_isometry _)
    · exact fun t => (C.isometry_embedding j t).comp ((F j).supportFlow_isometry _)

/-- The support transport of a correspondence of the original flows on the open pasts of the
base times, over a window `W`: the binary correspondence of the pointed past pairs of two of the
points, restricted to `W` (the case `K = I` of `pastSupportBinaryIn`). -/
def pastSupportBinary (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) W) (i j : ι)
    (h₁ : W ⊆ I i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ I j ∩ Iic (t₀ j : ℝ)) :
    MetricFlowPair.BinaryCorrespondence.{u, v}
      (((F i).pointedPastPair (t₀ i) (x i)).restrict h₁)
      (((F j).pointedPastPair (t₀ j) (x j)).restrict h₂) :=
  C.pastSupportBinaryIn x (fun _ => subset_rfl) (fun _ => by simp) i j h₁ h₂

variable {C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) W} {i j : ι}

/-- **Support transport.** An admissible comparison of the backward kernel flows of two points,
in a correspondence of the original flows on the open pasts, is an admissible comparison with
the same radius, exceptional set and retained set of the two pointed past pairs over conull
enlargements of the time domains, restricted to the window: the couplings are pulled back to the
products of the supports, and all kernel costs are the original ones. -/
def AdmissibleComparison.pastSupportIn {h₁ : W ⊆ K i ∩ Iic (t₀ i : ℝ)}
    {h₂ : W ⊆ K j ∩ Iic (t₀ j : ℝ)} {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison i j
      ((F i).kernelFlowFrom (t₀ i) (x i) inter_subset_left fun _ hs => hs.2.le)
      ((F j).kernelFlowFrom (t₀ j) (x j) inter_subset_left fun _ hs => hs.2.le) J r) :
    (C.pastSupportBinaryIn x hIK hK i j h₁ h₂).AdmissibleComparison false true
      (((F i).pointedPastPairIn (hIK i) (hK i) (t₀ i) (x i)).restrict h₁).conjugate
      (((F j).pointedPastPairIn (hIK j) (hK j) (t₀ j) (x j)).restrict h₂).conjugate J r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined := D.defined
  coupling t := (D.coupling t).comap (Prod.map Subtype.val Subtype.val)
  isCoupling t := by
    refine Measure.isCoupling_comap_prodMap ((F i).supportFlow_measurableEmbedding _)
      ((F j).supportFlow_measurableEmbedding _) ?_
    have hD := D.isCoupling t
    exact ⟨hD.fst_eq.trans ((F i).map_pointedPastPair_probability (t₀ i) (x i)
        ⟨t, C.subset_domain i (D.defined t.2).1⟩).symm,
      hD.snd_eq.trans ((F j).map_pointedPastPair_probability (t₀ j) (x j)
        ⟨t, C.subset_domain j (D.defined t.2).2⟩).symm⟩
  volume_le := D.volume_le
  kernel_cost_le s t hst := by
    calc _ = ∫⁻ p, C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst
          (Prod.map Subtype.val Subtype.val p) ∂(D.coupling t).comap
            (Prod.map Subtype.val Subtype.val) := by
          refine lintegral_congr fun p => ?_
          have e₁ := (F i).map_supportFlow_kernelProbability
            ⟨s, (C.subset_domain i (D.defined s.2).1).1⟩
            ⟨t, (C.subset_domain i (D.defined t.2).1).1⟩ hst p.1
            (C.measurable_embedding i ⟨s, (D.defined s.2).1⟩)
          have e₂ := (F j).map_supportFlow_kernelProbability
            ⟨s, (C.subset_domain j (D.defined s.2).2).1⟩
            ⟨t, (C.subset_domain j (D.defined t.2).2).1⟩ hst p.2
            (C.measurable_embedding j ⟨s, (D.defined s.2).2⟩)
          exact congrArg₂ wassersteinOnePrimal e₁ e₂
      _ ≤ ∫⁻ p, C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst p
          ∂D.coupling t :=
        Measure.lintegral_comp_prodMap_comap_le ((F i).supportFlow_measurableEmbedding _)
          ((F j).supportFlow_measurableEmbedding _) _ _
      _ ≤ _ := D.kernel_cost_le s t hst

/-- **Support transport.** An admissible comparison of the backward kernel flows of two points,
in a correspondence of the original flows on the open pasts, is an admissible comparison with
the same radius, exceptional set and retained set of the two pointed past pairs restricted to
the window (the case `K = I` of `AdmissibleComparison.pastSupportIn`). -/
def AdmissibleComparison.pastSupport {h₁ : W ⊆ I i ∩ Iic (t₀ i : ℝ)}
    {h₂ : W ⊆ I j ∩ Iic (t₀ j : ℝ)} {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison i j
      ((F i).kernelFlowFrom (t₀ i) (x i) inter_subset_left fun _ hs => hs.2.le)
      ((F j).kernelFlowFrom (t₀ j) (x j) inter_subset_left fun _ hs => hs.2.le) J r) :
    (C.pastSupportBinary x i j h₁ h₂).AdmissibleComparison false true
      (((F i).pointedPastPair (t₀ i) (x i)).restrict h₁).conjugate
      (((F j).pointedPastPair (t₀ j) (x j)).restrict h₂).conjugate J r :=
  D.pastSupportIn x (fun _ => subset_rfl) (fun _ => by simp)

variable (C i j) in
/-- The support transport over a window differing from the ambient time set only by a null set
(with the window part of the exceptional set, the retained set cut by the window, and the new
window times exceptional), for pointed past pairs over conull enlargements of the time
domains. -/
def pastSupportWindowBinaryIn (h₁ : W ⊆ K i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ K j ∩ Iic (t₀ j : ℝ))
    {B : Set ℝ} (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) B) :
    MetricFlowPair.BinaryCorrespondence.{u, v}
      (((F i).pointedPastPairIn (hIK i) (hK i) (t₀ i) (x i)).restrict h₁)
      (((F j).pointedPastPairIn (hIK j) (hK j) (t₀ j) (x j)).restrict h₂) :=
  ((C.extendAmbient (subset_union_left : B ⊆ B ∪ W)).restrictTime
    (subset_union_right : W ⊆ B ∪ W)).pastSupportBinaryIn x hIK hK i j h₁ h₂

variable (C i j) in
/-- The support transport over a window differing from the ambient time set only by a null set
(with the window part of the exceptional set, the retained set cut by the window, and the new
window times exceptional). -/
def pastSupportWindowBinary (h₁ : W ⊆ I i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ I j ∩ Iic (t₀ j : ℝ))
    {B : Set ℝ} (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) B) :
    MetricFlowPair.BinaryCorrespondence.{u, v}
      (((F i).pointedPastPair (t₀ i) (x i)).restrict h₁)
      (((F j).pointedPastPair (t₀ j) (x j)).restrict h₂) :=
  ((C.extendAmbient (subset_union_left : B ⊆ B ∪ W)).restrictTime
    (subset_union_right : W ⊆ B ∪ W)).pastSupportBinary x i j h₁ h₂

/-- **Pointed past pairs are compared by their kernel flows**, over conull enlargements `K` of
the time domains. Let a correspondence of the original flows on the open pasts of the base times
have ambient time set `B`, and let `W` be a null-measurable window in the closed pasts of two base
times IN THE ENLARGED TIME SETS, differing from `B` only by a null set. The intrinsic distance of
the two pointed past pairs restricted to `W` is at most the distance of the backward kernel flows
of the two points within the correspondence. -/
theorem fDistance_pointedPastPairIn_restrict_le {B : Set ℝ} (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) B) (i j : ι)
    (h₁ : W ⊆ K i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ K j ∩ Iic (t₀ j : ℝ))
    (hW : NullMeasurableSet W volume) (hnull : volume (W \ B) = 0) (J : Set ℝ) :
    MetricFlowPair.fDistance
        (((F i).pointedPastPairIn (hIK i) (hK i) (t₀ i) (x i)).restrict h₁)
        (((F j).pointedPastPairIn (hIK j) (hK j) (t₀ j) (x j)).restrict h₂) (J ∩ W) ≤
      C.fDistanceWithin i j
        ((F i).kernelFlowFrom (t₀ i) (x i) inter_subset_left fun _ hs => hs.2.le)
        ((F j).kernelFlowFrom (t₀ j) (x j) inter_subset_left fun _ hs => hs.2.le) J :=
  le_fDistanceWithin fun _ D => MetricFlowPair.fDistance_le_of_comparison _ _ _
    (C.pastSupportWindowBinaryIn x hIK hK i j h₁ h₂) ((D.toWindow hW hnull).pastSupportIn x hIK hK)

/-- **Pointed past pairs are compared by their kernel flows.** Let a correspondence of the
original flows on the open pasts of the base times have ambient time set `B`, and let `W` be a
measurable window in the closed pasts of two base times, differing from `B` only by a null set.
The intrinsic distance of the two pointed past pairs restricted to `W` is at most the distance of
the backward kernel flows of the two points within the correspondence. -/
theorem fDistance_pointedPastPair_restrict_le {B : Set ℝ} (C : Correspondence.{u, v}
      (fun k => (F k).restrict (inter_subset_left : I k ∩ Iio (t₀ k : ℝ) ⊆ I k)) B) (i j : ι)
    (h₁ : W ⊆ I i ∩ Iic (t₀ i : ℝ)) (h₂ : W ⊆ I j ∩ Iic (t₀ j : ℝ))
    (hW : NullMeasurableSet W volume) (hnull : volume (W \ B) = 0) (J : Set ℝ) :
    MetricFlowPair.fDistance (((F i).pointedPastPair (t₀ i) (x i)).restrict h₁)
        (((F j).pointedPastPair (t₀ j) (x j)).restrict h₂) (J ∩ W) ≤
      C.fDistanceWithin i j
        ((F i).kernelFlowFrom (t₀ i) (x i) inter_subset_left fun _ hs => hs.2.le)
        ((F j).kernelFlowFrom (t₀ j) (x j) inter_subset_left fun _ hs => hs.2.le) J :=
  fDistance_pointedPastPairIn_restrict_le x (fun _ => subset_rfl)
    (fun _ => by simp) C i j h₁ h₂ hW hnull J

end Support

end Bamler.MetricFlow.Correspondence
