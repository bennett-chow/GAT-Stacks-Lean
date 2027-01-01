/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFullExtension
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.CorrespondenceConullRestriction
import RicciFlow.Bamler.MetricFlow.ComparisonEnlargeAmbientTime
/-! # Laws of the full extension of a correspondence
Journal Remark 6.2 extends a correspondence to the disjoint union with unit gaps (the gap union,
`CorrespondenceFullExtension`) of all flow slices over the limit domain and asserts that this
"does not change the convergence behavior". The forward direction is
`ConvergesWithin.fullExtension`. This module closes the four advisories of the third worker's
acceptance of that formalization.

1. **The converse.** Distinct gap-union components lie at distance at least one. A comparison of
   radius below one within the full extension therefore discards every time at which the original
   correspondence does not embed both flows, and it pulls back to the original correspondence with
   the same couplings (`fDistanceWithin_fullExtension_eq_of_lt_one`). The within-distances agree
   after truncation at one (`min_fDistanceWithin_fullExtension_one`). Comparisons of radius at
   least one may couple measures across gap-union components, so only the truncated distances are
   asserted to agree. Convergence within the full extension also forces the limit domain to be
   covered up to a null set. So `convergesWithin_fullExtension_iff` needs no hypothesis and holds
   for every retained set.
2. **Compact time-intervals.** `convergesWithinOnCompacts_fullExtension_iff`.
3. **Ambient time set exactly `I∞`.** Convergence within a correspondence forces its ambient
   times outside `I∞` to be null (`ConvergesWithin.volume_diff_eq_zero`). The restriction of the
   full extension to `I∞` embeds every flow at exactly its actual times in `I∞`
   (`restrictTime_fullExtension_times`). Convergence within it is equivalent to convergence within
   the original correspondence together with that nullity
   (`convergesWithin_iff_restrictTime_fullExtension`). On compact time-intervals the restriction
   to `I∞` changes nothing (`convergesWithinOnCompacts_restrictTime_fullExtension_iff`).
4. **Instances.** If the original ambient slices are complete, the gap-union fibres are complete:
   the flow slices are complete. If the ambient slices are separable and the index type is
   countable, the gap-union fibres are separable. Both hold for the gap-union extension and the
   full extension.

The arguments use two general notions. In a `KernelCostExtension`, a correspondence over a larger
ambient time set reproduces the kernel costs at the original common times. Under `SeparatedOff`,
the two flows are embedded at distance at least one off the original common times.

The `wedge` names of these laws and instances (before 2026-11-01) are deprecated aliases.
-/
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
universe u v v' v'' w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B B' : Set ℝ}

/-- A correspondence `D` over `B` reproduces the kernel transport costs of a correspondence `C`
between the `i`-th and `j`-th flows. Every common embedding time of `C` is one of `D`, with the
same cost for every pair of actual backward kernel rows. -/
structure KernelCostExtension (C : Correspondence.{u, v} F A) (D : Correspondence.{u, v'} F B)
    (i j : ι) : Prop where
  /-- Every common embedding time of `C` is a common embedding time of `D`. -/
  commonTimes_subset : C.commonTimes i j ⊆ D.commonTimes i j
  /-- The two correspondences assign the same kernel transport costs there. -/
  kernelTransportCost_eq : ∀ (s t : C.commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice (C.leftTime i j t) × (F j).Slice (C.rightTime i j t)),
    D.kernelTransportCost i j ⟨s, commonTimes_subset s.2⟩ ⟨t, commonTimes_subset t.2⟩ hst p =
      C.kernelTransportCost i j s t hst p

/-- Off the common embedding times of `C`, `D` embeds the `i`-th and `j`-th flows at mutual
distance at least one. -/
def SeparatedOff (C : Correspondence.{u, v} F A) (D : Correspondence.{u, v'} F B) (i j : ι) :
    Prop :=
  ∀ t : D.commonTimes i j, (t : ℝ) ∉ C.commonTimes i j →
    ∀ (x : (F i).Slice (D.leftTime i j t)) (y : (F j).Slice (D.rightTime i j t)),
      1 ≤ edist (D.embedding i ⟨t, t.2.1⟩ x) (D.embedding j ⟨t, t.2.2⟩ y)

namespace KernelCostExtension
variable {C : Correspondence.{u, v} F A} {D : Correspondence.{u, v'} F B} {i j : ι}

/-- An ambient embedding reproduces every kernel transport cost. -/
theorem ofAmbientEmbedding {D : Correspondence.{u, v'} F A} (e : AmbientEmbedding C D)
    (i j : ι) : KernelCostExtension C D i j where
  commonTimes_subset _ h := ⟨e.times_subset i h.1, e.times_subset j h.2⟩
  kernelTransportCost_eq s t hst p := e.kernelTransportCost_eq i j s t hst p

/-- Kernel cost extensions compose. -/
theorem trans {E : Correspondence.{u, v''} F B'} (e : KernelCostExtension C D i j)
    (f : KernelCostExtension D E i j) : KernelCostExtension C E i j where
  commonTimes_subset := e.commonTimes_subset.trans f.commonTimes_subset
  kernelTransportCost_eq s t hst p :=
    (f.kernelTransportCost_eq ⟨s, e.commonTimes_subset s.2⟩ ⟨t, e.commonTimes_subset t.2⟩ hst
      p).trans (e.kernelTransportCost_eq s t hst p)

/-- Restricting both ambient time sets to one window keeps a kernel cost extension. -/
theorem restrictTime (e : KernelCostExtension C D i j) (W : Set ℝ) :
    KernelCostExtension (C.restrictTime (inter_subset_left : A ∩ W ⊆ A))
      (D.restrictTime (inter_subset_left : B ∩ W ⊆ B)) i j where
  commonTimes_subset t ht := by
    have hc := e.commonTimes_subset ⟨ht.1.1, ht.2.1⟩
    exact ⟨⟨hc.1, D.subset_ambient i hc.1, ht.1.2.2⟩, ⟨hc.2, D.subset_ambient j hc.2, ht.1.2.2⟩⟩
  kernelTransportCost_eq s t hst p :=
    e.kernelTransportCost_eq ⟨s, s.2.1.1, s.2.2.1⟩ ⟨t, t.2.1.1, t.2.2.1⟩ hst p
end KernelCostExtension

/-- Enlarging the ambient time set reproduces every kernel transport cost. -/
theorem kernelCostExtension_extendAmbient (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    (i j : ι) : KernelCostExtension C (C.extendAmbient hAB) i j where
  commonTimes_subset _ h := h
  kernelTransportCost_eq s t hst p := C.extendAmbient_kernelTransportCost hAB i j s t hst p

/-- The gap-union extension reproduces every kernel transport cost. -/
theorem kernelCostExtension_gapUnionExtension (C : Correspondence.{u, v} F A) (i j : ι) :
    KernelCostExtension C C.gapUnionExtension i j :=
  .ofAmbientEmbedding C.ambientEmbeddingGapUnionExtension i j

/-- The full extension reproduces every kernel transport cost. -/
theorem kernelCostExtension_fullExtension (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    (i j : ι) : KernelCostExtension C (C.fullExtension hAB) i j :=
  (kernelCostExtension_extendAmbient C hAB i j).trans
    ((C.extendAmbient hAB).kernelCostExtension_gapUnionExtension i j)

/-- Where the original correspondence embeds a flow, the gap-union extension embeds it in the
component of the original ambient slice. -/
theorem gapUnionExtension_embedding_fst_of_mem (C : Correspondence.{u, v} F A) {i : ι}
    (t : C.gapUnionExtension.times i) (h : (t : ℝ) ∈ C.times i)
    (x : (F i).Slice ⟨t, C.gapUnionExtension.subset_domain i t.2⟩) :
    Option.map Subtype.val (Sigma.fst (C.gapUnionExtension.embedding i t x)) = none := by
  simp [gapUnionExtension, h, gapUnionAmbient]

/-- Elsewhere, the gap-union extension embeds a flow in the component of its own slice. -/
theorem gapUnionExtension_embedding_fst_of_not_mem (C : Correspondence.{u, v} F A) {i : ι}
    (t : C.gapUnionExtension.times i) (h : (t : ℝ) ∉ C.times i)
    (x : (F i).Slice ⟨t, C.gapUnionExtension.subset_domain i t.2⟩) :
    Option.map Subtype.val (Sigma.fst (C.gapUnionExtension.embedding i t x)) = some i := by
  simp [gapUnionExtension, h, gapUnionSlice]

private theorem one_le_edist_of_fst_ne (C : Correspondence.{u, v} F A) (t : A)
    {a b : C.GapUnionFiber t} (h : a.1 ≠ b.1) : 1 ≤ edist a b := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Metric.Sigma.one_le_dist_of_ne h a.2 b.2)

/-- Off the common embedding times of the original correspondence, its gap-union extension embeds
two distinct flows in different gap-union components, at distance at least one. -/
theorem separatedOff_gapUnionExtension (C : Correspondence.{u, v} F A) {i j : ι} (hij : i ≠ j) :
    SeparatedOff C C.gapUnionExtension i j := by
  intro t ht x y
  apply one_le_edist_of_fst_ne C ⟨t, t.2.1.2⟩
  intro h
  have h' := congrArg (Option.map Subtype.val) h
  by_cases hi : (t : ℝ) ∈ C.times i
  · have hj : (t : ℝ) ∉ C.times j := fun hj => ht ⟨hi, hj⟩
    rw [gapUnionExtension_embedding_fst_of_mem C ⟨t, t.2.1⟩ hi,
      gapUnionExtension_embedding_fst_of_not_mem C ⟨t, t.2.2⟩ hj] at h'
    exact Option.some_ne_none j h'.symm
  · rw [gapUnionExtension_embedding_fst_of_not_mem C ⟨t, t.2.1⟩ hi] at h'
    by_cases hj : (t : ℝ) ∈ C.times j
    · rw [gapUnionExtension_embedding_fst_of_mem C ⟨t, t.2.2⟩ hj] at h'
      exact Option.some_ne_none i h'
    · rw [gapUnionExtension_embedding_fst_of_not_mem C ⟨t, t.2.2⟩ hj] at h'
      exact hij (Option.some_injective _ h')

/-- Off the common embedding times of the original correspondence, its full extension embeds two
distinct flows at distance at least one. -/
theorem separatedOff_fullExtension (C : Correspondence.{u, v} F A) (hAB : A ⊆ B) {i j : ι}
    (hij : i ≠ j) : SeparatedOff C (C.fullExtension hAB) i j :=
  (C.extendAmbient hAB).separatedOff_gapUnionExtension hij

/-- Restricting both ambient time sets to one window keeps the separation. -/
theorem SeparatedOff.restrictTime {C : Correspondence.{u, v} F A}
    {D : Correspondence.{u, v'} F B} {i j : ι} (h : SeparatedOff C D i j) (W : Set ℝ) :
    SeparatedOff (C.restrictTime (inter_subset_left : A ∩ W ⊆ A))
      (D.restrictTime (inter_subset_left : B ∩ W ⊆ B)) i j := fun t ht x y =>
  h ⟨t, t.2.1.1, t.2.2.1⟩ (fun hc => ht ⟨⟨hc.1, C.subset_ambient i hc.1, t.2.1.2.2⟩,
    ⟨hc.2, C.subset_ambient j hc.2, t.2.1.2.2⟩⟩) x y

variable {C : Correspondence.{u, v} F A} {D : Correspondence.{u, v'} F B} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}

/-- A comparison of radius below one keeps only common embedding times of `C` when `D` separates
the two flows off them: a coupling at any other time would cost at least one. -/
theorem AdmissibleComparison.diff_exceptional_subset (Bc : D.AdmissibleComparison i j μ ν J r)
    (hsep : SeparatedOff C D i j) (hr : r < 1) : B \ Bc.exceptional ⊆ C.commonTimes i j := by
  intro t ht
  by_contra hC
  have := (Bc.isCoupling ⟨t, ht⟩).isProbabilityMeasure
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r :=
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Bc.coupling ⟨t, ht⟩ := by
          rw [lintegral_const, measure_univ, one_mul]
      _ ≤ _ := lintegral_mono fun p => hsep ⟨t, Bc.defined ht⟩ hC p.1 p.2
      _ ≤ _ := Bc.coupling_cost_le ⟨t, ht⟩
  exact (ENNReal.ofReal_lt_one.mpr hr).not_ge hone

/-- A separating comparison of radius below one bounds the volume of the added ambient times. -/
theorem AdmissibleComparison.volume_diff_le_of_separatedOff
    (Bc : D.AdmissibleComparison i j μ ν J r) (hsep : SeparatedOff C D i j) (hr : r < 1) :
    volume (B \ A) ≤ ENNReal.ofReal (r ^ 2) :=
  (measure_mono fun _ ht => by_contra fun he =>
    ht.2 (C.subset_ambient i (Bc.diff_exceptional_subset hsep hr ⟨ht.1, he⟩).1)).trans
    Bc.volume_le

private theorem mem_diff_of_mem_diff_union {E : Set ℝ} {t : ℝ} (ht : t ∈ B \ (E ∪ (B \ A))) :
    t ∈ A \ E :=
  ⟨by_contra fun h => ht.2 (Or.inr ⟨ht.1, h⟩), fun he => ht.2 (Or.inl he)⟩

private theorem mem_diff_of_mem_diff_inter (hAB : A ⊆ B) {E : Set ℝ} {t : ℝ}
    (ht : t ∈ A \ (E ∩ A)) : t ∈ B \ E :=
  ⟨hAB ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩

/-- Move a comparison into a null ambient enlargement that reproduces the kernel costs. The
exceptional set gains exactly the added times; the radius, retained set and couplings are
unchanged. -/
def AdmissibleComparison.mapCostExtension (Dc : C.AdmissibleComparison i j μ ν J r)
    (e : KernelCostExtension C D i j) (hAB : A ⊆ B) (hnull : volume (B \ A) = 0) :
    D.AdmissibleComparison i j μ ν J r where
  positive := Dc.positive
  exceptional := Dc.exceptional ∪ (B \ A)
  measurable_exceptional := Dc.measurable_exceptional.union (NullMeasurableSet.of_null hnull)
  exceptional_subset := union_subset (Dc.exceptional_subset.trans hAB) sdiff_subset
  retained t ht := ⟨hAB (Dc.retained ht).1,
    fun h => h.elim (Dc.retained ht).2 fun h' => h'.2 (Dc.retained ht).1⟩
  defined t ht := e.commonTimes_subset (Dc.defined (mem_diff_of_mem_diff_union ht))
  coupling t := Dc.coupling ⟨t, mem_diff_of_mem_diff_union t.2⟩
  isCoupling t := Dc.isCoupling ⟨t, mem_diff_of_mem_diff_union t.2⟩
  volume_le := (measure_union_le _ _).trans (by rw [hnull, add_zero]; exact Dc.volume_le)
  kernel_cost_le s t hst :=
    calc _ = ∫⁻ p, C.kernelTransportCost i j (Dc.commonTime ⟨s, mem_diff_of_mem_diff_union s.2⟩)
          (Dc.commonTime ⟨t, mem_diff_of_mem_diff_union t.2⟩) hst p
          ∂Dc.coupling ⟨t, mem_diff_of_mem_diff_union t.2⟩ :=
        lintegral_congr fun p => e.kernelTransportCost_eq _ _ hst p
      _ ≤ _ := Dc.kernel_cost_le _ _ hst

/-- Pull a comparison back from a null ambient enlargement that reproduces the kernel costs,
when its nonexceptional times are common embedding times of `C`. The exceptional set is exactly
its part in `A`; the radius, retained set and couplings are unchanged. -/
def AdmissibleComparison.comapCostExtension (Bc : D.AdmissibleComparison i j μ ν J r)
    (e : KernelCostExtension C D i j) (hAB : A ⊆ B) (hnull : volume (B \ A) = 0)
    (hdef : B \ Bc.exceptional ⊆ C.commonTimes i j) : C.AdmissibleComparison i j μ ν J r where
  positive := Bc.positive
  exceptional := Bc.exceptional ∩ A
  measurable_exceptional := by
    have he : Bc.exceptional ∩ A = Bc.exceptional \ (B \ A) := by
      ext t
      exact ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩,
        fun h => ⟨h.1, by_contra fun hA => h.2 ⟨Bc.exceptional_subset h.1, hA⟩⟩⟩
    rw [he]
    exact Bc.measurable_exceptional.diff (NullMeasurableSet.of_null hnull)
  exceptional_subset := inter_subset_right
  retained t ht := ⟨C.subset_ambient i (hdef (Bc.retained ht)).1, fun h => (Bc.retained ht).2 h.1⟩
  defined t ht := hdef (mem_diff_of_mem_diff_inter hAB ht)
  coupling t := Bc.coupling ⟨t, mem_diff_of_mem_diff_inter hAB t.2⟩
  isCoupling t := Bc.isCoupling ⟨t, mem_diff_of_mem_diff_inter hAB t.2⟩
  volume_le := (measure_mono inter_subset_left).trans Bc.volume_le
  kernel_cost_le s t hst :=
    calc _ = ∫⁻ p, D.kernelTransportCost i j
          (Bc.commonTime ⟨s, mem_diff_of_mem_diff_inter hAB s.2⟩)
          (Bc.commonTime ⟨t, mem_diff_of_mem_diff_inter hAB t.2⟩) hst p
          ∂Bc.coupling ⟨t, mem_diff_of_mem_diff_inter hAB t.2⟩ :=
        lintegral_congr fun p =>
          (e.kernelTransportCost_eq ⟨s, hdef (mem_diff_of_mem_diff_inter hAB s.2)⟩
            ⟨t, hdef (mem_diff_of_mem_diff_inter hAB t.2)⟩ hst p).symm
      _ ≤ _ := Bc.kernel_cost_le _ _ hst

namespace KernelCostExtension

/-- A null ambient enlargement reproducing the kernel costs can only decrease within-distances. -/
theorem fDistanceWithin_le (e : KernelCostExtension C D i j) (hAB : A ⊆ B)
    (hnull : volume (B \ A) = 0) : D.fDistanceWithin i j μ ν J ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ Dc => fDistanceWithin_le_of_comparison (Dc.mapCostExtension e hAB hnull)

/-- Below one, a separated null ambient enlargement reproducing the kernel costs has exactly the
original within-distance. -/
theorem fDistanceWithin_eq_of_lt_one (e : KernelCostExtension C D i j) (hAB : A ⊆ B)
    (hnull : volume (B \ A) = 0) (hsep : SeparatedOff C D i j)
    (h : D.fDistanceWithin i j μ ν J < 1) :
    D.fDistanceWithin i j μ ν J = C.fDistanceWithin i j μ ν J := by
  refine le_antisymm (e.fDistanceWithin_le hAB hnull) (le_of_forall_gt fun c hc => ?_)
  obtain ⟨r, ⟨Bc⟩, hr⟩ := fDistanceWithin_lt_iff.mp (lt_min hc h)
  have hr1 : r < 1 := ENNReal.ofReal_lt_one.mp (hr.trans_le (min_le_right _ _))
  exact (fDistanceWithin_le_of_comparison (Bc.comapCostExtension e hAB hnull
    (Bc.diff_exceptional_subset hsep hr1))).trans_lt (hr.trans_le (min_le_left _ _))

/-- A separated null ambient enlargement reproducing the kernel costs has the original
within-distance after truncation at one. -/
theorem min_fDistanceWithin_one (e : KernelCostExtension C D i j) (hAB : A ⊆ B)
    (hnull : volume (B \ A) = 0) (hsep : SeparatedOff C D i j) :
    min (D.fDistanceWithin i j μ ν J) 1 = min (C.fDistanceWithin i j μ ν J) 1 := by
  rcases lt_or_ge (D.fDistanceWithin i j μ ν J) 1 with h | h
  · rw [e.fDistanceWithin_eq_of_lt_one hAB hnull hsep h]
  · rw [min_eq_right h, min_eq_right (h.trans (e.fDistanceWithin_le hAB hnull))]
end KernelCostExtension

/-- If the separated within-distances along a filter tend to zero, the added ambient times form a
null set. -/
theorem volume_diff_eq_zero_of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot] {a : κ → ι}
    {μs : ∀ k, (F (a k)).ConjugateHeatFlow} (hsep : ∀ k, SeparatedOff C D (a k) j)
    (h : Tendsto (fun k => D.fDistanceWithin (a k) j (μs k) ν J) l (𝓝 0)) :
    volume (B \ A) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have hδ : 0 < min 1 (ε : ℝ) := lt_min one_pos hε
  obtain ⟨k, hk⟩ := (h.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).exists
  obtain ⟨r, ⟨Bc⟩, hr⟩ := fDistanceWithin_lt_iff.mp hk
  have hr' : r < min 1 (ε : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hr
  have h₁ : r < 1 := hr'.trans_le (min_le_left _ _)
  have h₂ : r < ε := hr'.trans_le (min_le_right _ _)
  calc volume (B \ A) ≤ ENNReal.ofReal (r ^ 2) :=
        Bc.volume_diff_le_of_separatedOff (hsep k) h₁
    _ ≤ 0 + ε := by
        rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Bc.positive])

/-- Along any filter, the within-distances in a separated ambient enlargement reproducing the
kernel costs tend to zero exactly when the added ambient times are null and the original
within-distances tend to zero. -/
theorem tendsto_fDistanceWithin_iff_of_separatedOff {κ : Type*} {l : Filter κ} [l.NeBot]
    {a : κ → ι} {μs : ∀ k, (F (a k)).ConjugateHeatFlow} (hAB : A ⊆ B)
    (e : ∀ k, KernelCostExtension C D (a k) j) (hsep : ∀ k, SeparatedOff C D (a k) j) :
    Tendsto (fun k => D.fDistanceWithin (a k) j (μs k) ν J) l (𝓝 0) ↔
      volume (B \ A) = 0 ∧ Tendsto (fun k => C.fDistanceWithin (a k) j (μs k) ν J) l (𝓝 0) := by
  constructor
  · intro h
    have hnull := volume_diff_eq_zero_of_tendsto hsep h
    refine ⟨hnull, h.congr' ?_⟩
    filter_upwards [h.eventually_lt_const (zero_lt_one : (0 : ℝ≥0∞) < 1)] with k hk
    exact (e k).fDistanceWithin_eq_of_lt_one hAB hnull (hsep k) hk
  · rintro ⟨hnull, h⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => (e k).fDistanceWithin_le hAB hnull

/-- Journal Remark 6.2, distance form: below one, the full extension over a null enlargement of
the ambient time set has exactly the original within-distance between two distinct flows. -/
theorem fDistanceWithin_fullExtension_eq_of_lt_one (C : Correspondence.{u, v} F A)
    (hAB : A ⊆ B) (hnull : volume (B \ A) = 0) (hij : i ≠ j)
    (h : (C.fullExtension hAB).fDistanceWithin i j μ ν J < 1) :
    (C.fullExtension hAB).fDistanceWithin i j μ ν J = C.fDistanceWithin i j μ ν J :=
  (kernelCostExtension_fullExtension C hAB i j).fDistanceWithin_eq_of_lt_one hAB hnull
    (separatedOff_fullExtension C hAB hij) h

/-- Journal Remark 6.2, distance form: the full extension over a null enlargement of the ambient
time set has the original within-distances between distinct flows after truncation at one. -/
theorem min_fDistanceWithin_fullExtension_one (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    (hnull : volume (B \ A) = 0) (hij : i ≠ j) :
    min ((C.fullExtension hAB).fDistanceWithin i j μ ν J) 1 =
      min (C.fDistanceWithin i j μ ν J) 1 :=
  (kernelCostExtension_fullExtension C hAB i j).min_fDistanceWithin_one hAB hnull
    (separatedOff_fullExtension C hAB hij)

/-- Below one, the gap-union extension has exactly the original within-distance between two distinct
flows. -/
theorem fDistanceWithin_gapUnionExtension_eq_of_lt_one (C : Correspondence.{u, v} F A)
    (hij : i ≠ j) (h : C.gapUnionExtension.fDistanceWithin i j μ ν J < 1) :
    C.gapUnionExtension.fDistanceWithin i j μ ν J = C.fDistanceWithin i j μ ν J :=
  (kernelCostExtension_gapUnionExtension C i j).fDistanceWithin_eq_of_lt_one subset_rfl
    (by rw [sdiff_self, measure_empty]) (separatedOff_gapUnionExtension C hij) h

/-- The gap-union extension has the original within-distances between distinct flows after
truncation at one. -/
theorem min_fDistanceWithin_gapUnionExtension_one (C : Correspondence.{u, v} F A) (hij : i ≠ j) :
    min (C.gapUnionExtension.fDistanceWithin i j μ ν J) 1 = min (C.fDistanceWithin i j μ ν J) 1 :=
  (kernelCostExtension_gapUnionExtension C i j).min_fDistanceWithin_one subset_rfl
    (by rw [sdiff_self, measure_empty]) (separatedOff_gapUnionExtension C hij)

/-- Restricting the ambient time set to a conull subset that contains the retained set does not
change the within-distance. -/
theorem fDistanceWithin_restrictTime_eq_of_null (C : Correspondence.{u, v} F A) (hBA : B ⊆ A)
    (hJB : J ⊆ B) (hnull : volume (A \ B) = 0) :
    (C.restrictTime hBA).fDistanceWithin i j μ ν J = C.fDistanceWithin i j μ ν J :=
  le_antisymm (fDistanceWithin_restrictConullTime_le hBA hJB hnull)
    (le_fDistanceWithin fun _ Dc => fDistanceWithin_le_of_comparison
      (Dc.enlargeAmbientTime hBA (NullMeasurableSet.of_null hnull) le_rfl
        (by rw [hnull, zero_add]; exact Dc.volume_le)))

/-! ### Complete and separable gap-union fibres -/

/-- Each gap-union component is complete when the original ambient slice is: flow slices are
complete. -/
instance gapUnionComponent.completeSpace (C : Correspondence.{u, v} F A) (t : A)
    [CompleteSpace (C.Space t)] : ∀ k, CompleteSpace (C.gapUnionComponent t k)
  | none => inferInstanceAs (CompleteSpace (ULift (C.Space t)))
  | some i => inferInstanceAs (CompleteSpace (ULift ((F i.1).Slice ⟨t, i.2⟩)))

/-- The gap-union fibre is complete when the original ambient slice is. -/
instance GapUnionFiber.completeSpace (C : Correspondence.{u, v} F A) (t : A)
    [CompleteSpace (C.Space t)] : CompleteSpace (C.GapUnionFiber t) :=
  Metric.Sigma.completeSpace

/-- The ambient slices of the gap-union extension are complete when the original ones are. -/
instance gapUnionExtension_completeSpace (C : Correspondence.{u, v} F A) (t : A)
    [CompleteSpace (C.Space t)] : CompleteSpace (C.gapUnionExtension.Space t) :=
  inferInstanceAs (CompleteSpace (C.GapUnionFiber t))

private theorem separableSpace_ulift {X : Type*} [TopologicalSpace X] [SeparableSpace X] :
    SeparableSpace (ULift.{v} X) :=
  ULift.up_surjective.denseRange.separableSpace continuous_uliftUp

private theorem separableSpace_sigma {κ : Type*} [Countable κ] {E : κ → Type*}
    [∀ k, TopologicalSpace (E k)] [∀ k, SeparableSpace (E k)] : SeparableSpace (Σ k, E k) := by
  choose s hsc hsd using fun k => exists_countable_dense (E k)
  refine ⟨⟨⋃ k, Sigma.mk k '' s k, countable_iUnion fun k => (hsc k).image _, ?_⟩⟩
  rintro ⟨k, y⟩
  exact closure_mono (subset_iUnion (fun k => Sigma.mk k '' s k) k)
    (mem_closure_image continuous_sigmaMk.continuousAt (hsd k y))

/-- Each gap-union component is separable when the original ambient slice is: flow slices are
separable. -/
instance gapUnionComponent.separableSpace (C : Correspondence.{u, v} F A) (t : A)
    [SeparableSpace (C.Space t)] : ∀ k, SeparableSpace (C.gapUnionComponent t k)
  | none => separableSpace_ulift
  | some _ => separableSpace_ulift

/-- For a countable index type, the gap-union fibre is separable when the original ambient slice
is. -/
instance GapUnionFiber.separableSpace [Countable ι] (C : Correspondence.{u, v} F A) (t : A)
    [SeparableSpace (C.Space t)] : SeparableSpace (C.GapUnionFiber t) :=
  separableSpace_sigma

/-- For a countable index type, the ambient slices of the gap-union extension are separable when the
original ones are. -/
instance gapUnionExtension_separableSpace [Countable ι] (C : Correspondence.{u, v} F A) (t : A)
    [SeparableSpace (C.Space t)] : SeparableSpace (C.gapUnionExtension.Space t) :=
  inferInstanceAs (SeparableSpace (C.GapUnionFiber t))

/-- The ambient slices of the full extension are complete when the original ones are. -/
instance fullExtension_completeSpace (C : Correspondence.{u, v} F A) (hAB : A ⊆ B)
    [∀ t, CompleteSpace (C.Space t)] (t : B) : CompleteSpace ((C.fullExtension hAB).Space t) :=
  inferInstanceAs (CompleteSpace ((C.extendAmbient hAB).GapUnionFiber t))

/-- For a countable index type, the ambient slices of the full extension are separable when the
original ones are. -/
instance fullExtension_separableSpace [Countable ι] (C : Correspondence.{u, v} F A)
    (hAB : A ⊆ B) [∀ t, SeparableSpace (C.Space t)] (t : B) :
    SeparableSpace ((C.fullExtension hAB).Space t) :=
  inferInstanceAs (SeparableSpace ((C.extendAmbient hAB).GapUnionFiber t))

/-! The former `wedge` names (until 2026-11-01). The aliases of instances are not instances. -/

@[deprecated (since := "2026-11-01")]
alias kernelCostExtension_wedgeExtension := kernelCostExtension_gapUnionExtension
@[deprecated (since := "2026-11-01")]
alias wedgeExtension_embedding_fst_of_mem := gapUnionExtension_embedding_fst_of_mem
@[deprecated (since := "2026-11-01")]
alias wedgeExtension_embedding_fst_of_not_mem := gapUnionExtension_embedding_fst_of_not_mem
@[deprecated (since := "2026-11-01")]
alias separatedOff_wedgeExtension := separatedOff_gapUnionExtension
@[deprecated (since := "2026-11-01")]
alias fDistanceWithin_wedgeExtension_eq_of_lt_one := fDistanceWithin_gapUnionExtension_eq_of_lt_one
@[deprecated (since := "2026-11-01")]
alias min_fDistanceWithin_wedgeExtension_one := min_fDistanceWithin_gapUnionExtension_one
@[deprecated (since := "2026-11-01")]
alias wedgeComponent.completeSpace := gapUnionComponent.completeSpace
@[deprecated (since := "2026-11-01")]
alias WedgeFiber.completeSpace := GapUnionFiber.completeSpace
@[deprecated (since := "2026-11-01")]
alias wedgeExtension_completeSpace := gapUnionExtension_completeSpace
@[deprecated (since := "2026-11-01")]
alias wedgeComponent.separableSpace := gapUnionComponent.separableSpace
@[deprecated (since := "2026-11-01")]
alias WedgeFiber.separableSpace := GapUnionFiber.separableSpace
@[deprecated (since := "2026-11-01")]
alias wedgeExtension_separableSpace := gapUnionExtension_separableSpace
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Journal Remark 6.2, converse: convergence within the full extension over `A ∪ I∞` implies
convergence within the original correspondence, uniformly over the same retained set. In
particular it forces `I∞ \ A` to be null. -/
theorem ConvergesWithin.of_fullExtension
    (h : ConvergesWithin P (C.fullExtension (subset_union_left : A ⊆ A ∪ I none)) J) :
    ConvergesWithin P C J := by
  have key := (tendsto_fDistanceWithin_iff_of_separatedOff (l := atTop) (a := some)
    (C := C) (D := C.fullExtension (subset_union_left : A ⊆ A ∪ I none)) subset_union_left
    (fun _ => kernelCostExtension_fullExtension C _ _ _)
    (fun n => separatedOff_fullExtension C _ (Option.some_ne_none n))).mp h.2.2
  rw [union_sdiff_left] at key
  exact (convergesWithin_iff _ _ _).mpr key

/-- Journal Remark 6.2: convergence within a correspondence and within its full extension over
`A ∪ I∞` are equivalent, uniformly over every retained set. -/
theorem convergesWithin_fullExtension_iff :
    ConvergesWithin P (C.fullExtension (subset_union_left : A ⊆ A ∪ I none)) J ↔
      ConvergesWithin P C J :=
  ⟨ConvergesWithin.of_fullExtension, ConvergesWithin.fullExtension⟩

/-- Journal Remark 6.2 on compact time-intervals: convergence within a correspondence and within
its full extension over `A ∪ I∞` are equivalent on compact time-intervals, uniformly over every
retained set. -/
theorem convergesWithinOnCompacts_fullExtension_iff :
    ConvergesWithinOnCompacts P (C.fullExtension (subset_union_left : A ⊆ A ∪ I none)) J ↔
      ConvergesWithinOnCompacts P C J := by
  rw [convergesWithinOnCompacts_iff, convergesWithinOnCompacts_iff]
  refine forall₂_congr fun a b => forall_congr' fun hab => ?_
  have key := tendsto_fDistanceWithin_iff_of_separatedOff (l := atTop) (a := some)
    (C := C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A))
    (D := (C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
      (inter_subset_left : (A ∪ I none) ∩ Icc a b ⊆ A ∪ I none))
    (μs := fun n => (P (some n)).conjugate) (ν := (P none).conjugate) (J := J ∩ Icc a b)
    (inter_subset_inter_left _ subset_union_left)
    (fun _ => (kernelCostExtension_fullExtension C _ _ _).restrictTime _)
    (fun n => (separatedOff_fullExtension C _ (Option.some_ne_none n)).restrictTime _)
  have hdiff : ((A ∪ I none) ∩ Icc a b) \ (A ∩ Icc a b) = Icc a b \ A := by
    ext t
    exact ⟨fun ht => ⟨ht.1.2, fun hA => ht.2 ⟨hA, ht.1.2⟩⟩,
      fun ht => ⟨⟨Or.inr (hab ht.1), ht.1⟩, fun h => ht.2 h.1⟩⟩
  rw [key, hdiff, sdiff_eq_empty.mpr (hab.trans subset_union_right), measure_empty]
  exact ⟨fun h => ⟨h.2.2.1, h.2.1, h.2.2.2⟩, fun h => ⟨rfl, h.2.1, h.1, h.2.2⟩⟩

/-- The restriction of the full extension to the limit domain `I∞` embeds every flow at exactly
its actual times in `I∞`. -/
theorem restrictTime_fullExtension_times (o : Option ℕ) :
    ((C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
      (subset_union_right : I none ⊆ A ∪ I none)).times o = (P o).times ∩ I none := by
  ext t
  simp only [restrictTime_times, fullExtension_times, mem_inter_iff, mem_union]
  tauto

/-- The restriction of the full extension to the limit domain `I∞` embeds the limit at all of its
actual times. -/
theorem restrictTime_fullExtension_times_none :
    ((C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
      (subset_union_right : I none ⊆ A ∪ I none)).times none = (P none).times := by
  rw [restrictTime_fullExtension_times]
  exact inter_eq_left.mpr (P none).subset

/-- Journal Remark 6.2 with ambient time set exactly the limit domain `I∞`. Restrict the full
extension to `I∞`; it embeds every flow at exactly its actual times in `I∞`. Convergence within
the original correspondence is equivalent to convergence within this restriction together with
nullity of the ambient times outside `I∞`, uniformly over every retained set. -/
theorem convergesWithin_iff_restrictTime_fullExtension :
    ConvergesWithin P C J ↔ volume (A \ I none) = 0 ∧
      ConvergesWithin P ((C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
        (subset_union_right : I none ⊆ A ∪ I none)) J := by
  have hnull (hA : volume (A \ I none) = 0) : volume ((A ∪ I none) \ I none) = 0 := by
    rwa [union_sdiff_right]
  constructor
  · intro h
    have hA := h.volume_diff_eq_zero
    have h' := h.fullExtension
    obtain ⟨n, hn⟩ := h'.2.1.exists
    have hJ : J ⊆ I none := fun t ht =>
      (P none).subset ((C.fullExtension subset_union_left).subset_domain none (hn ht).2)
    refine ⟨hA, (convergesWithin_iff _ _ _).mpr ⟨by rw [sdiff_self, measure_empty], ?_⟩⟩
    exact h'.2.2.congr fun n => (fDistanceWithin_restrictTime_eq_of_null _ _ hJ (hnull hA)).symm
  · rintro ⟨hA, h⟩
    obtain ⟨n, hn⟩ := h.2.1.exists
    have hJ : J ⊆ I none := fun t ht => (hn ht).2.2
    refine convergesWithin_fullExtension_iff.mp ((convergesWithin_iff _ _ _).mpr
      ⟨by rw [sdiff_eq_empty.mpr subset_union_right, measure_empty], ?_⟩)
    exact h.2.2.congr fun n => fDistanceWithin_restrictTime_eq_of_null _ _ hJ (hnull hA)

/-- When the ambient times outside `I∞` are null, for instance when `A ⊆ I∞`, convergence within
the original correspondence and within the restriction of its full extension to `I∞` are
equivalent, uniformly over every retained set. -/
theorem convergesWithin_restrictTime_fullExtension_iff (hA : volume (A \ I none) = 0) :
    ConvergesWithin P ((C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
      (subset_union_right : I none ⊆ A ∪ I none)) J ↔ ConvergesWithin P C J := by
  rw [convergesWithin_iff_restrictTime_fullExtension (C := C)]
  exact ⟨fun h => ⟨hA, h⟩, And.right⟩

/-- On compact time-intervals, restricting the full extension to `I∞` changes nothing: convergence
within a correspondence and within the restriction of its full extension to `I∞` are
equivalent on compact time-intervals, uniformly over every retained set. -/
theorem convergesWithinOnCompacts_restrictTime_fullExtension_iff :
    ConvergesWithinOnCompacts P ((C.fullExtension (subset_union_left : A ⊆ A ∪ I none)).restrictTime
      (subset_union_right : I none ⊆ A ∪ I none)) J ↔ ConvergesWithinOnCompacts P C J := by
  rw [← convergesWithinOnCompacts_fullExtension_iff (C := C), convergesWithinOnCompacts_iff,
    convergesWithinOnCompacts_iff]
  refine forall₂_congr fun a b => forall_congr' fun hab => ?_
  set E := C.fullExtension (subset_union_left : A ⊆ A ∪ I none)
  have hle (n : ℕ) : (E.restrictTime (inter_subset_left : (A ∪ I none) ∩ Icc a b ⊆ A ∪ I none)
      ).fDistanceWithin (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b) =
      ((E.restrictTime (subset_union_right : I none ⊆ A ∪ I none)).restrictTime
        (inter_subset_left : I none ∩ Icc a b ⊆ I none)).fDistanceWithin (some n) none
        (P (some n)).conjugate (P none).conjugate (J ∩ Icc a b) := by
    have h₁ : (A ∪ I none) ∩ Icc a b ⊆ I none ∩ Icc a b := fun t ht => ⟨hab ht.2, ht.2⟩
    have h₂ : I none ∩ Icc a b ⊆ (A ∪ I none) ∩ Icc a b := fun t ht => ⟨Or.inr ht.1, ht.2⟩
    have e₁ : KernelCostExtension (E.restrictTime
        (inter_subset_left : (A ∪ I none) ∩ Icc a b ⊆ A ∪ I none))
        ((E.restrictTime (subset_union_right : I none ⊆ A ∪ I none)).restrictTime
          (inter_subset_left : I none ∩ Icc a b ⊆ I none)) (some n) none :=
      ⟨fun t ht => ⟨⟨⟨ht.1.1, hab ht.1.2.2⟩, h₁ ht.1.2⟩, ⟨⟨ht.2.1, hab ht.2.2.2⟩, h₁ ht.2.2⟩⟩,
        fun _ _ _ _ => rfl⟩
    have e₂ : KernelCostExtension
        ((E.restrictTime (subset_union_right : I none ⊆ A ∪ I none)).restrictTime
          (inter_subset_left : I none ∩ Icc a b ⊆ I none))
        (E.restrictTime (inter_subset_left : (A ∪ I none) ∩ Icc a b ⊆ A ∪ I none))
        (some n) none :=
      ⟨fun t ht => ⟨⟨ht.1.1.1, h₂ ht.1.2⟩, ⟨ht.2.1.1, h₂ ht.2.2⟩⟩, fun _ _ _ _ => rfl⟩
    exact le_antisymm (e₂.fDistanceWithin_le h₂ (by rw [sdiff_eq_empty.mpr h₁, measure_empty]))
      (e₁.fDistanceWithin_le h₁ (by rw [sdiff_eq_empty.mpr h₂, measure_empty]))
  simp only [hle, sdiff_eq_empty.mpr hab, sdiff_eq_empty.mpr (hab.trans subset_union_right),
    measure_empty]
end Bamler.MetricFlowPair
