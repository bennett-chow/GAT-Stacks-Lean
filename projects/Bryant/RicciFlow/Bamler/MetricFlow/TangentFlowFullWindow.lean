/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlow
import RicciFlow.Bamler.MetricFlow.PointedPastConvergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceBinaryModel
/-! # Tangent flows on the full window `[-T, 0]`
Journal Definition 6.22 compares the rescalings `(𝒳^{-t₀,λ_k}_{[-T,0]}, ν^{-t₀,λ_k}_{x₀})` with the
tangent flow on the FULL window `[-T, 0]`, and journal Remark 6.23 (Inventiones text) allows the
rescaled time domain to miss times of `[-T, 0]` as long as their local density tends to zero.
A `MetricFlowPair` over `[-T, 0]` exists only when the missing times are null, so the library
formulation `MetricFlowPair.IsPastTangentAlong` compares on the common window
`λ² (K - t₀) ∩ [-T, 0]` and asks separately for vanishing density of the missing ambient times.

This file formalizes the journal's full-window convergence directly at the level of
correspondences, where the raw flows may live on different time sets and missing times are
charged to the exceptional volume, and proves that it agrees with the library formulation.

* `MetricFlowPair.fDistanceOn P Q A J`: the intrinsic distance of two pairs over ANY window `A`,
  as the infimum over correspondences of their RAW flows over the ambient time set `A`. Every
  time of `A` where one of the flows is missing must be exceptional.
* `fDistance_restrict_eq_fDistanceOn`: for windows of both ambient time sets this is the
  intrinsic distance of the restricted pairs.
* `fDistanceOn_le_of_subset`: passing to a larger window costs the missing volume;
  `volume_sdiff_le_of_fDistanceOn_lt`: the missing volume is bounded by the squared distance;
  `fDistanceOn_eq_of_null`: conull windows give equal distances; quantitatively
  `fDistanceOn_le_add_sqrt` and `ofReal_sqrt_le_fDistanceOn`.
* For the tangent distances, with `δ` the rescaled missing ambient volume in `[-T, 0]`:
  `√δ ≤ d_full` (`ofReal_sqrt_le_fullTangentDistance`), `d_full ≤ d_window + √δ`
  (`fullTangentDistance_le_add`), and `d_window ≤ d_full` for null-measurable ambient time sets
  (`pastTangentDistance_le_fullTangentDistance`).
* `MetricFlowPair.fullTangentDistance`, `MetricFlowPair.IsFullTangentAlong`: the journal's
  full-window tangent convergence. `IsPastTangentAlong.isFullTangentAlong`: the library
  formulation implies it for every ambient time set; `isPastTangentAlong_iff_isFullTangentAlong`:
  they are equivalent for null-measurable ambient time sets (in particular intervals).
* `MetricFlowPair.isTangentFlowAlong_iff`: for a point of a metric flow pair, tangent convergence
  of the pair of the past over the ambient time set is tangent convergence of the pointed past
  pair of the flow over its actual times.
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

section Raw

/-- The time sets of two flows, indexed by `Bool`. -/
def boolTimes (I₁ I₂ : Set ℝ) : Bool → Set ℝ
  | false => I₁
  | true => I₂

/-- Two metric flows over possibly different time sets, indexed by `Bool`. -/
def boolFlows {I₁ I₂ : Set ℝ} (F : MetricFlow.{u} I₁) (G : MetricFlow.{u} I₂) :
    ∀ b, MetricFlow.{u} (boolTimes I₁ I₂ b)
  | false => F
  | true => G

variable {K₁ K₂ W A : Set ℝ} {P : MetricFlowPair.{u} K₁} {Q : MetricFlowPair.{u} K₂}

/-- The intrinsic distance of two pairs over a window `A`: the infimum, over correspondences of
the RAW flows of the pairs over the ambient time set `A`, of the distance of the distinguished
conjugate heat flows retaining `J`. Every time of `A` at which a flow is missing is exceptional,
so missing times are charged to the exceptional volume. -/
def fDistanceOn (P : MetricFlowPair.{u} K₁) (Q : MetricFlowPair.{u} K₂) (A J : Set ℝ) :
    ℝ≥0∞ :=
  ⨅ C : Correspondence.{u, u} (boolFlows P.flow Q.flow) A,
    C.fDistanceWithin false true P.conjugate Q.conjugate J

/-- Every correspondence of the raw flows, in any ambient universe, bounds the distance over its
window. -/
theorem fDistanceOn_le_within (C : Correspondence.{u, v} (boolFlows P.flow Q.flow) A)
    (J : Set ℝ) :
    fDistanceOn P Q A J ≤ C.fDistanceWithin false true P.conjugate Q.conjugate J := by
  obtain ⟨D, ht, _, _, ⟨e⟩⟩ := C.exists_binary_model
  exact (iInf_le _ D).trans_eq (e.fDistanceWithin_eq fun b => (ht b).symm.subset).symm

/-- Every admissible comparison of the raw flows bounds the distance over its window. -/
theorem fDistanceOn_le_of_comparison (C : Correspondence.{u, v} (boolFlows P.flow Q.flow) A)
    {J : Set ℝ} {r : ℝ} (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    fDistanceOn P Q A J ≤ ENNReal.ofReal r :=
  (fDistanceOn_le_within C J).trans (MetricFlow.Correspondence.fDistanceWithin_le_of_comparison B)

/-- A strict upper bound for the distance over a window is witnessed by an admissible
comparison of the raw flows. -/
theorem fDistanceOn_lt_iff {J : Set ℝ} {a : ℝ≥0∞} :
    fDistanceOn P Q A J < a ↔ ∃ (C : Correspondence.{u, u} (boolFlows P.flow Q.flow) A) (r : ℝ),
      Nonempty (C.AdmissibleComparison false true P.conjugate Q.conjugate J r) ∧
        ENNReal.ofReal r < a := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := iInf_lt_iff.mp h
    obtain ⟨r, hr, hra⟩ := fDistanceWithin_lt_iff.mp hC
    exact ⟨C, r, hr, hra⟩
  · rintro ⟨C, r, ⟨B⟩, hr⟩
    exact (fDistanceOn_le_of_comparison C B).trans_lt hr

/-- A binary correspondence of the restrictions of two pairs to a common window, read as a
correspondence of the raw flows over the window. -/
def BinaryCorrespondence.toRaw (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂)
    (C : BinaryCorrespondence.{u, v} (P.restrict h₁) (Q.restrict h₂)) :
    Correspondence.{u, v} (boolFlows P.flow Q.flow) W where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact fun t ht => (C.subset_domain _ ht).2
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact fun t x => C.embedding _ t x
  isometry_embedding b := by cases b <;> exact fun t => C.isometry_embedding _ t

/-- A correspondence of the raw flows of two pairs over a common window of their ambient time
sets, read as a binary correspondence of the restricted pairs. -/
def BinaryCorrespondence.ofRaw (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂)
    (C : Correspondence.{u, v} (boolFlows P.flow Q.flow) W) :
    BinaryCorrespondence.{u, v} (P.restrict h₁) (Q.restrict h₂) where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by
    cases b <;> exact fun t ht => ⟨C.subset_ambient _ ht, C.subset_domain _ ht⟩
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact fun t x => C.embedding _ t x
  isometry_embedding b := by cases b <;> exact fun t => C.isometry_embedding _ t

/-- Comparisons of the restricted pairs are comparisons of the raw flows, with the same data. -/
def BinaryCorrespondence.toRawComparison (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂)
    (C : BinaryCorrespondence.{u, v} (P.restrict h₁) (Q.restrict h₂)) {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true (P.restrict h₁).conjugate (Q.restrict h₂).conjugate
      J r) :
    (C.toRaw h₁ h₂).AdmissibleComparison false true P.conjugate Q.conjugate J r where
  positive := B.positive
  exceptional := B.exceptional
  measurable_exceptional := B.measurable_exceptional
  exceptional_subset := B.exceptional_subset
  retained := B.retained
  defined := B.defined
  coupling := B.coupling
  isCoupling := B.isCoupling
  volume_le := B.volume_le
  kernel_cost_le := B.kernel_cost_le

/-- Comparisons of the raw flows are comparisons of the restricted pairs, with the same data. -/
def BinaryCorrespondence.ofRawComparison (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂)
    (C : Correspondence.{u, v} (boolFlows P.flow Q.flow) W) {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true P.conjugate Q.conjugate J r) :
    (BinaryCorrespondence.ofRaw h₁ h₂ C).AdmissibleComparison false true
      (P.restrict h₁).conjugate (Q.restrict h₂).conjugate J r where
  positive := B.positive
  exceptional := B.exceptional
  measurable_exceptional := B.measurable_exceptional
  exceptional_subset := B.exceptional_subset
  retained := B.retained
  defined := B.defined
  coupling := B.coupling
  isCoupling := B.isCoupling
  volume_le := B.volume_le
  kernel_cost_le := B.kernel_cost_le

/-- **The intrinsic distance of restrictions is the distance over the window.** For a window
of both ambient time sets, the intrinsic distance of the restricted pairs is the distance of the
raw flows over the window. -/
theorem fDistance_restrict_eq_fDistanceOn (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂) (J : Set ℝ) :
    fDistance (P.restrict h₁) (Q.restrict h₂) J = fDistanceOn P Q W J := by
  refine le_antisymm (le_iInf fun C => le_fDistanceWithin fun _ B => ?_)
    (le_fDistance _ _ J fun C _ => le_fDistanceWithin fun _ B => ?_)
  · exact fDistance_le_of_comparison _ _ J _ (BinaryCorrespondence.ofRawComparison h₁ h₂ C B)
  · exact fDistanceOn_le_of_comparison _ (BinaryCorrespondence.toRawComparison h₁ h₂ C B)

/-- Restricting the window to a null-measurable subwindow, and cutting the retained set, cannot
increase the distance. -/
theorem fDistanceOn_restrict_le (hWA : W ⊆ A) (hW : NullMeasurableSet W volume) (J : Set ℝ) :
    fDistanceOn P Q W (J ∩ W) ≤ fDistanceOn P Q A J :=
  le_iInf fun C => le_fDistanceWithin fun _ B =>
    fDistanceOn_le_of_comparison (C.restrictTime hWA) (B.restrictSubset hWA hW)

/-- Restrict an admissible comparison to a subwindow of conull complement, read as the new
ambient time set. -/
def _root_.Bamler.MetricFlow.Correspondence.AdmissibleComparison.restrictConull {ι : Type*}
    {I : ι → Set ℝ} {F : ∀ k, MetricFlow.{u} (I k)} {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (hWA : W ⊆ A) (hnull : volume (A \ W) = 0)
    (hJ : J ⊆ W) : (C.restrictTime hWA).AdmissibleComparison i j μ ν J r where
  positive := D.positive
  exceptional := D.exceptional ∩ W
  measurable_exceptional := by
    have he : D.exceptional ∩ W = D.exceptional \ (A \ W) := by
      ext t
      exact ⟨fun h => ⟨h.1, fun h' => h'.2 h.2⟩,
        fun h => ⟨h.1, by_contra fun hn => h.2 ⟨D.exceptional_subset h.1, hn⟩⟩⟩
    rw [he]
    exact D.measurable_exceptional.diff (NullMeasurableSet.of_null hnull)
  exceptional_subset _ ht := ht.2
  retained t ht := ⟨hJ ht, fun h => (D.retained ht).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ A \ D.exceptional := ⟨hWA ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨(D.defined hgood).1, ht.1⟩, ⟨(D.defined hgood).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  isCoupling t := D.isCoupling ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le
    ⟨s, hWA s.2.1, fun he => s.2.2 ⟨he, s.2.1⟩⟩ ⟨t, hWA t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩ hst

/-- Windows differing by a null set give the same distance. -/
theorem fDistanceOn_eq_of_null (hWA : W ⊆ A) (hnull : volume (A \ W) = 0) {J : Set ℝ}
    (hJ : J ⊆ W) : fDistanceOn P Q A J = fDistanceOn P Q W J := by
  refine le_antisymm (le_iInf fun C => le_fDistanceWithin fun _ B => ?_)
    (le_iInf fun C => le_fDistanceWithin fun _ B => ?_)
  · exact fDistanceOn_le_of_comparison _ (B.extendAmbientConull hWA hnull)
  · exact fDistanceOn_le_of_comparison _ (B.restrictConull hWA hnull hJ)

/-- **Passing to a larger window costs the missing volume.** If the distance over a window `W`
is less than `r`, and the volume of the part of a null-measurable larger window `A` outside `W`
plus `r²` is at most `R²`, then the distance over `A` is at most `R`: the missing part of `A`
(through a measurable hull) is declared exceptional. -/
theorem fDistanceOn_le_of_subset (hWA : W ⊆ A) (hA : NullMeasurableSet A volume) {r R : ℝ}
    (hd : fDistanceOn P Q W ∅ < ENNReal.ofReal r) (hrR : r ≤ R)
    (hvol : volume (A \ W) + ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (R ^ 2)) :
    fDistanceOn P Q A ∅ ≤ ENNReal.ofReal R := by
  obtain ⟨C, r', ⟨B⟩, hr'⟩ := fDistanceOn_lt_iff.mp hd
  have hr'r : r' ≤ r := ((ENNReal.ofReal_lt_ofReal_iff'.mp hr').1).le
  let H : Set ℝ := toMeasurable volume (A \ W) ∩ A
  have hH : ∀ t ∈ A, t ∉ H → t ∈ W := fun t ht hn =>
    by_contra fun hw => hn ⟨subset_toMeasurable _ _ ⟨ht, hw⟩, ht⟩
  let C' := C.extendAmbient hWA
  have hgood (t : ℝ) (ht : t ∈ A \ (H ∪ B.exceptional)) : t ∈ W \ B.exceptional :=
    ⟨hH t ht.1 fun h => ht.2 (Or.inl h), fun h => ht.2 (Or.inr h)⟩
  let D : C'.AdmissibleComparison false true P.conjugate Q.conjugate ∅ R :=
    { positive := B.positive.trans_le (hr'r.trans hrR)
      exceptional := H ∪ B.exceptional
      measurable_exceptional :=
        ((measurableSet_toMeasurable _ _).nullMeasurableSet.inter hA).union
          B.measurable_exceptional
      exceptional_subset := union_subset inter_subset_right (B.exceptional_subset.trans hWA)
      retained := empty_subset _
      defined := fun t ht => B.defined (hgood t ht)
      coupling := fun t => B.coupling ⟨t, hgood t t.2⟩
      isCoupling := fun t => B.isCoupling ⟨t, hgood t t.2⟩
      volume_le := by
        refine (measure_union_le _ _).trans ?_
        refine (add_le_add ((measure_mono inter_subset_left).trans_eq
          (measure_toMeasurable _)) (B.volume_le.trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ B.positive.le hr'r 2)))).trans hvol
      kernel_cost_le := fun s t hst => by
        calc _ = ∫⁻ p, C.kernelTransportCost false true (B.commonTime ⟨s, hgood s s.2⟩)
              (B.commonTime ⟨t, hgood t t.2⟩) hst p ∂B.coupling ⟨t, hgood t t.2⟩ :=
            lintegral_congr fun p => C.extendAmbient_kernelTransportCost hWA false true
              (B.commonTime ⟨s, hgood s s.2⟩) (B.commonTime ⟨t, hgood t t.2⟩) hst p
          _ ≤ ENNReal.ofReal r' := B.kernel_cost_le _ _ hst
          _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (hr'r.trans hrR) }
  exact fDistanceOn_le_of_comparison C' D

/-- **The missing volume is bounded by the squared distance.** If the distance over a window is
less than `r`, the part of the window where one of the two pairs is not defined has volume at
most `r²`. -/
theorem volume_sdiff_le_of_fDistanceOn_lt {J : Set ℝ} {r : ℝ}
    (hd : fDistanceOn P Q A J < ENNReal.ofReal r) :
    volume (A \ (P.times ∩ Q.times)) ≤ ENNReal.ofReal (r ^ 2) := by
  obtain ⟨C, r', ⟨B⟩, hr'⟩ := fDistanceOn_lt_iff.mp hd
  have hr'r : r' ≤ r := ((ENNReal.ofReal_lt_ofReal_iff'.mp hr').1).le
  refine (measure_mono fun t ht => ?_).trans (B.volume_le.trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ B.positive.le hr'r 2)))
  by_contra hn
  have hc := B.defined ⟨ht.1, hn⟩
  exact ht.2 ⟨C.subset_domain false hc.1, C.subset_domain true hc.2⟩

/-- **Quantitative upper bound.** The distance over a larger window is at most the distance over
a subwindow plus the square root of the missing volume. -/
theorem fDistanceOn_le_add_sqrt (hWA : W ⊆ A) (hA : NullMeasurableSet A volume)
    (hfin : volume (A \ W) ≠ ⊤) :
    fDistanceOn P Q A ∅ ≤
      fDistanceOn P Q W ∅ + ENNReal.ofReal (Real.sqrt (volume (A \ W)).toReal) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hdW : fDistanceOn P Q W ∅ < fDistanceOn P Q W ∅ + ε :=
    ENNReal.lt_add_right (lt_of_le_of_lt le_self_add hlt).ne (by exact_mod_cast hε.ne')
  obtain ⟨r, hr0, hdr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdW
  set δ := (volume (A \ W)).toReal
  have hδ : 0 ≤ δ := ENNReal.toReal_nonneg
  have hs := Real.sq_sqrt hδ
  have hss := Real.sqrt_nonneg δ
  refine (fDistanceOn_le_of_subset hWA hA hdr (le_add_of_nonneg_right hss) ?_).trans ?_
  · rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add hδ (sq_nonneg r)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · rw [ENNReal.ofReal_add hr0 hss, add_right_comm]
    exact add_le_add_left hrε.le _

/-- **Quantitative lower bound.** The square root of the volume of the part of a window where one
of the two pairs is not defined is at most their distance over the window. -/
theorem ofReal_sqrt_le_fDistanceOn {J : Set ℝ} (hfin : volume (A \ (P.times ∩ Q.times)) ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (volume (A \ (P.times ∩ Q.times))).toReal) ≤
      fDistanceOn P Q A J := by
  by_contra hlt
  obtain ⟨r, hr0, hdr, hrs⟩ := ENNReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have hvol := volume_sdiff_le_of_fDistanceOn_lt hdr
  have hrs' : r < Real.sqrt (volume (A \ (P.times ∩ Q.times))).toReal :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp hrs).1
  have hsq : r ^ 2 < (volume (A \ (P.times ∩ Q.times))).toReal := by
    have := pow_lt_pow_left₀ hrs' hr0 two_ne_zero
    rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at this
  refine (not_lt.mpr hvol) ?_
  rw [← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (sq_nonneg r) hsq)).mpr hsq

end Raw

section Tangent

variable {K : Set ℝ}

/-- The full-window tangent distance at scale `c` and depth `T` of the rescaling `R^{-t₀,c}` of
a pair `R` over `K` from a pair `Q` over `(-∞, 0]`: the distance over the FULL window `[-T, 0]`
of the raw flows (journal Definition 6.22), with the missing rescaled times exceptional. -/
def fullTangentDistance (R : MetricFlowPair.{u} K) (t₀ : ℝ)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℝ≥0) [NeZero c] (T : ℝ) : ℝ≥0∞ :=
  fDistanceOn (R.shiftRescale t₀ c) Q (Icc (-T) 0) ∅

/-- Journal Definition 6.22 on the full windows, along given nonzero scales: `Q ∈ 𝔽^*_{(-∞,0]}`,
and for every `T > 0` the rescalings `R^{-t₀,λ_k}` converge to `Q` on the full window `[-T, 0]`
in the distance of the raw flows over `[-T, 0]`. -/
def IsFullTangentAlong (R : MetricFlowPair.{u} K) (t₀ : ℝ)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] : Prop :=
  Q.HasSingletonSlice 0 ∧
    ∀ T : ℝ, 0 < T → Tendsto (fun k => R.fullTangentDistance t₀ Q (scale k) T) atTop (𝓝 0)

variable {R : MetricFlowPair.{u} K} {t₀ : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

theorem pastWindow_subset_Icc (K : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) :
    pastWindow K t₀ c T ⊆ Icc (-T) 0 :=
  inter_subset_right

/-- The window tangent distance is the distance of the raw flows over the common window. -/
theorem pastTangentDistance_eq_fDistanceOn (c : ℝ≥0) [NeZero c] (T : ℝ) :
    R.pastTangentDistance t₀ Q c T = fDistanceOn (R.shiftRescale t₀ c) Q (pastWindow K t₀ c T) ∅ :=
  fDistance_restrict_eq_fDistanceOn _ _ ∅

/-- The part of `[-T, 0]` outside the common window is missed by the rescaled actual times. -/
theorem Icc_sdiff_pastWindow_subset (c : ℝ≥0) [NeZero c] (T : ℝ) :
    Icc (-T) 0 \ pastWindow K t₀ c T ⊆ Icc (-T) 0 \ ((R.shiftRescale t₀ c).times ∩ Q.times) :=
  fun _ ht => ⟨ht.1, fun h => ht.2 ⟨parabolicTimes_mono R.subset h.1, ht.1⟩⟩

/-- The rescaled missing ambient times at depth `T` have finite volume. -/
theorem volume_Icc_sdiff_pastWindow_ne_top (c : ℝ≥0) (T : ℝ) :
    volume (Icc (-T) 0 \ pastWindow K t₀ c T) ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

/-- **Main's quantitative bounds, upper.** The full-window tangent distance is at most the window
tangent distance plus the square root of the rescaled missing ambient volume. -/
theorem fullTangentDistance_le_add (c : ℝ≥0) [NeZero c] (T : ℝ) :
    R.fullTangentDistance t₀ Q c T ≤ R.pastTangentDistance t₀ Q c T +
      ENNReal.ofReal (Real.sqrt (volume (Icc (-T) 0 \ pastWindow K t₀ c T)).toReal) := by
  rw [pastTangentDistance_eq_fDistanceOn]
  exact fDistanceOn_le_add_sqrt (pastWindow_subset_Icc K t₀ c T)
    measurableSet_Icc.nullMeasurableSet (volume_Icc_sdiff_pastWindow_ne_top c T)

/-- **Main's quantitative bounds, missing volume.** The square root of the rescaled missing
ambient volume is at most the full-window tangent distance. -/
theorem ofReal_sqrt_le_fullTangentDistance (c : ℝ≥0) [NeZero c] (T : ℝ) :
    ENNReal.ofReal (Real.sqrt (volume (Icc (-T) 0 \ pastWindow K t₀ c T)).toReal) ≤
      R.fullTangentDistance t₀ Q c T := by
  have hfin : volume (Icc (-T) 0 \ ((R.shiftRescale t₀ c).times ∩ Q.times)) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    (ofReal_sqrt_le_fDistanceOn (J := ∅) hfin)
  exact ENNReal.toReal_mono hfin (measure_mono (Icc_sdiff_pastWindow_subset c T))

/-- **Main's quantitative bounds, window.** For a null-measurable ambient time set, the window
tangent distance is at most the full-window tangent distance. -/
theorem pastTangentDistance_le_fullTangentDistance (hK : NullMeasurableSet K volume) (c : ℝ≥0)
    [NeZero c] (T : ℝ) : R.pastTangentDistance t₀ Q c T ≤ R.fullTangentDistance t₀ Q c T := by
  rw [pastTangentDistance_eq_fDistanceOn]
  have hW : NullMeasurableSet (pastWindow K t₀ c T) volume :=
    (nullMeasurableSet_parabolicTimes hK).inter measurableSet_Icc.nullMeasurableSet
  have := fDistanceOn_restrict_le (P := R.shiftRescale t₀ c) (Q := Q)
    (pastWindow_subset_Icc K t₀ c T) hW ∅
  rwa [empty_inter] at this

variable {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]

/-- **The window formulation implies the full-window formulation.** If the rescalings converge
on the common windows and the rescaled missing ambient times have vanishing density, they
converge on the full windows `[-T, 0]`, with the missing times charged as exceptional volume.
No measurability of the ambient time set is needed. -/
theorem IsPastTangentAlong.isFullTangentAlong (h : R.IsPastTangentAlong t₀ Q scale) :
    R.IsFullTangentAlong t₀ Q scale := by
  refine ⟨h.1, fun T hT => ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨e, he, -, heε⟩ : ∃ e : ℝ, 0 < e ∧ True ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, trivial, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hne, trivial, (ENNReal.ofReal_toReal hne).le⟩
  have he2 : 0 < e / 2 := half_pos he
  filter_upwards [(h.2.1 T hT).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he2)),
    (h.2.2 T hT).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
      (by positivity : 0 < e ^ 2 / 2)))] with k hd hm
  rw [pastTangentDistance_eq_fDistanceOn] at hd
  refine (fDistanceOn_le_of_subset (pastWindow_subset_Icc K t₀ (scale k) T)
    measurableSet_Icc.nullMeasurableSet hd (half_le_self he.le) ?_).trans heε
  refine (add_le_add hm.le le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The full-window formulation forces vanishing density** of the rescaled missing ambient
times, for every ambient time set. -/
theorem IsFullTangentAlong.tendsto_volume_sdiff (h : R.IsFullTangentAlong t₀ Q scale) (T : ℝ)
    (hT : 0 < T) :
    Tendsto (fun k => volume (Icc (-T) 0 \ pastWindow K t₀ (scale k) T)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨e, he, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (e ^ 2) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨Real.sqrt ε.toReal, Real.sqrt_pos.mpr (ENNReal.toReal_pos hε.ne' hne), ?_⟩
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
  filter_upwards [(h.2 T hT).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with k hk
  exact (measure_mono (Icc_sdiff_pastWindow_subset (scale k) T)).trans
    ((volume_sdiff_le_of_fDistanceOn_lt hk).trans heε)

/-- **The full-window formulation implies the window formulation** when the ambient time set is
null-measurable (for instance an interval). -/
theorem IsFullTangentAlong.isPastTangentAlong (h : R.IsFullTangentAlong t₀ Q scale)
    (hK : NullMeasurableSet K volume) : R.IsPastTangentAlong t₀ Q scale := by
  refine ⟨h.1, fun T hT => ?_, h.tendsto_volume_sdiff⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.2 T hT)
    (fun _ => bot_le) fun k => ?_
  rw [pastTangentDistance_eq_fDistanceOn]
  have hW : NullMeasurableSet (pastWindow K t₀ (scale k) T) volume :=
    (nullMeasurableSet_parabolicTimes hK).inter measurableSet_Icc.nullMeasurableSet
  have := fDistanceOn_restrict_le (P := R.shiftRescale t₀ (scale k)) (Q := Q)
    (pastWindow_subset_Icc K t₀ (scale k) T) hW ∅
  rwa [empty_inter] at this

/-- For a null-measurable ambient time set (for instance an interval), the window formulation of
journal Definition 6.22 with vanishing density of the missing ambient times is EQUIVALENT to the
journal's convergence on the full windows `[-T, 0]`. -/
theorem isPastTangentAlong_iff_isFullTangentAlong (hK : NullMeasurableSet K volume) :
    R.IsPastTangentAlong t₀ Q scale ↔ R.IsFullTangentAlong t₀ Q scale :=
  ⟨IsPastTangentAlong.isFullTangentAlong, fun h => h.isPastTangentAlong hK⟩

end Tangent

section Point

variable {I : Set ℝ} {P : MetricFlowPair.{u} I} {t₀ : P.times} {x₀ : P.flow.Slice t₀}
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- The common window of the pointed past pair of the flow over its actual times lies in the
common window of the pair of the past over the AMBIENT time set. -/
theorem tangentWindow_subset_pastWindow_pointedPast (c : ℝ≥0) (T : ℝ) :
    tangentWindow P.times t₀ c T ⊆ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T :=
  inter_subset_inter_left _ (parabolicTimes_mono (inter_subset_inter_left _ P.subset))

/-- The common windows of the pointed past pair of the flow over its actual times and of the
pair of the past over the AMBIENT time set differ by a null set. -/
theorem volume_pastWindow_sdiff_tangentWindow (c : ℝ≥0) [NeZero c] (T : ℝ) :
    volume (pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T \ tangentWindow P.times t₀ c T) = 0 := by
  refine measure_mono_null (fun s hs => ?_)
    (volume_parabolicTimes_eq_zero (c := c) (t₀ := -((c : ℝ) ^ 2 * t₀)) P.null_compl)
  exact ⟨hs.1.1.1, fun hP => hs.2 ⟨⟨hP, hs.1.1.2⟩, hs.1.2⟩⟩

/-- The window tangent distances of the pair of the past over the AMBIENT time set and of the
pointed past pair of the flow over its actual times agree: the windows differ by a null set. -/
theorem pastTangentDistance_pointedPast (c : ℝ≥0) [NeZero c] (T : ℝ) :
    (P.pointedPast t₀ x₀).pastTangentDistance t₀ Q c T =
      P.flow.tangentDistance t₀ x₀ Q c T := by
  rw [tangentDistance_eq_pastTangentDistance, pastTangentDistance_eq_fDistanceOn,
    pastTangentDistance_eq_fDistanceOn]
  exact fDistanceOn_eq_of_null (tangentWindow_subset_pastWindow_pointedPast c T)
    (volume_pastWindow_sdiff_tangentWindow c T) (empty_subset _)

/-- The rescaled missing times of the pair of the past over the AMBIENT time set and of the
pointed past pair of the flow over its actual times have the same volume in `[-T, 0]`. -/
theorem volume_Icc_sdiff_pastWindow_pointedPast (c : ℝ≥0) [NeZero c] (T : ℝ) :
    volume (Icc (-T) 0 \ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T) =
      volume (Icc (-T) 0 \ tangentWindow P.times t₀ c T) := by
  refine le_antisymm (measure_mono (sdiff_subset_sdiff_right
    (tangentWindow_subset_pastWindow_pointedPast c T))) ?_
  calc volume (Icc (-T) 0 \ tangentWindow P.times t₀ c T)
      ≤ volume ((Icc (-T) 0 \ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T) ∪
          (pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T \ tangentWindow P.times t₀ c T)) := by
        refine measure_mono fun s hs => ?_
        by_cases h : s ∈ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T
        · exact Or.inr ⟨h, hs.2⟩
        · exact Or.inl ⟨hs.1, h⟩
    _ ≤ volume (Icc (-T) 0 \ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T) +
          volume (pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T \ tangentWindow P.times t₀ c T) :=
        measure_union_le _ _
    _ = volume (Icc (-T) 0 \ pastWindow (I ∩ Iic (t₀ : ℝ)) t₀ c T) := by
        rw [volume_pastWindow_sdiff_tangentWindow c T, add_zero]

variable {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]

/-- **Tangent flows of a pair are tangent flows of its flow.** For a point of a metric flow pair,
tangent convergence of the pair of the past over the closed past of the AMBIENT time set
(`MetricFlowPair.IsTangentFlowAlong`) is tangent convergence of the pointed past pair of the
flow over its actual times (`MetricFlow.IsTangentFlowAlong`, journal Definition 6.22 for the
metric flow). -/
theorem isTangentFlowAlong_iff :
    P.IsTangentFlowAlong t₀ x₀ Q scale ↔ P.flow.IsTangentFlowAlong t₀ x₀ Q scale := by
  unfold IsTangentFlowAlong IsPastTangentAlong MetricFlow.IsTangentFlowAlong
  simp only [pastTangentDistance_pointedPast, volume_Icc_sdiff_pastWindow_pointedPast]

/-- Tangent flows of a pair at a point are the tangent flows of its flow. -/
theorem isTangentFlowAt_iff : P.IsTangentFlowAt t₀ x₀ Q ↔ P.flow.IsTangentFlowAt t₀ x₀ Q := by
  unfold IsTangentFlowAt MetricFlow.IsTangentFlowAt
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    isTangentFlowAlong_iff

/-- Tangent flows of a pair at infinity are the tangent flows of its flow at infinity. -/
theorem isTangentFlowAtInfinity_iff :
    P.IsTangentFlowAtInfinity t₀ x₀ Q ↔ P.flow.IsTangentFlowAtInfinity t₀ x₀ Q := by
  unfold IsTangentFlowAtInfinity MetricFlow.IsTangentFlowAtInfinity
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    isTangentFlowAlong_iff

/-- For a point of a metric flow pair over an interval, Definition 6.22 in the window form is
the journal's convergence on the full windows `[-T, 0]`. -/
theorem isTangentFlowAlong_iff_isFullTangentAlong (hI : NullMeasurableSet I volume) :
    P.IsTangentFlowAlong t₀ x₀ Q scale ↔
      (P.pointedPast t₀ x₀).IsFullTangentAlong t₀ Q scale :=
  isPastTangentAlong_iff_isFullTangentAlong (hI.inter measurableSet_Iic.nullMeasurableSet)

end Point

end Bamler.MetricFlowPair
