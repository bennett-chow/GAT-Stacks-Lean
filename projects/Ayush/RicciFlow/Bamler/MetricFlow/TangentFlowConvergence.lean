/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlow
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact
/-! # Tangent flows converge within a correspondence on compact time-intervals
Journal Remark 6.23 (first part). By journal Theorem 6.6, the convergence in journal Definition
6.22 implies convergence on compact time-intervals within one complete separable correspondence
of the rescaled pairs of the past of the point and the tangent flow.

The comparison step is a general monotonicity: shrinking the common ambient window of two
restricted pairs to a measurable subwindow, and cutting the retained set, cannot increase their
intrinsic distance.

The remark holds for every pair `R` over an ambient time set `K` (journal Remark 6.23 as amended
in the Inventiones text: the time domain need not be `(-∞, 0]`). With ambient windows
`[t₀ - T/λ_k², t₀] ⊆ K` it is
`MetricFlowPair.IsPastTangentAlong.exists_convergesWithinOnCompacts_of_eventually_window`; for an
interval `K ∋ t₀` no window hypothesis is needed
(`MetricFlowPair.IsPastTangentAlong.exists_convergesWithinOnCompacts`), in particular for the
tangent flows of a metric flow pair over an interval, whose actual times need not contain any
interval (`MetricFlowPair.IsTangentFlowAlong.exists_convergesWithinOnCompacts`).
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
open MetricFlow

variable {I₁ I₂ D W : Set ℝ} {P : MetricFlowPair.{u} I₁} {Q : MetricFlowPair.{u} I₂}

/-- A binary correspondence of the restrictions of two pairs to `D`, cut to a subwindow `W`,
read as a binary correspondence of the restrictions to `W`. All embeddings are unchanged. -/
def cutBinaryWindow (h₁ : D ⊆ I₁) (h₂ : D ⊆ I₂) (hWD : W ⊆ D)
    (C : BinaryCorrespondence.{u, v} (P.restrict h₁) (Q.restrict h₂)) :
    BinaryCorrespondence.{u, v} (P.restrict (hWD.trans h₁)) (Q.restrict (hWD.trans h₂)) where
  Space t := C.Space ⟨t, hWD t.2⟩
  metric _ := C.metric _
  times b := C.times b ∩ W
  subset_domain b := by
    cases b <;> exact fun t ht => ⟨ht.2, (C.subset_domain _ ht.1).2⟩
  subset_ambient _ _ ht := ht.2
  embedding b := by
    cases b <;> exact fun t x => C.embedding _ ⟨t, t.2.1⟩ x
  isometry_embedding b := by
    cases b <;> exact fun t => C.isometry_embedding _ ⟨t, t.2.1⟩

/-- An actual comparison of the restrictions to `D`, cut to a measurable subwindow `W`. The
exceptional set is its part in `W`, the retained set is cut by `W`, and the couplings are
unchanged. -/
def cutBinaryWindowComparison (h₁ : D ⊆ I₁) (h₂ : D ⊆ I₂) (hWD : W ⊆ D) (hW : MeasurableSet W)
    {C : BinaryCorrespondence.{u, v} (P.restrict h₁) (Q.restrict h₂)} {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true (P.restrict h₁).conjugate (Q.restrict h₂).conjugate
      J r) :
    (cutBinaryWindow h₁ h₂ hWD C).AdmissibleComparison false true
      (P.restrict (hWD.trans h₁)).conjugate (Q.restrict (hWD.trans h₂)).conjugate (J ∩ W) r where
  positive := B.positive
  exceptional := B.exceptional ∩ W
  measurable_exceptional := B.measurable_exceptional.inter hW.nullMeasurableSet
  exceptional_subset _ ht := ht.2
  retained _ ht := ⟨ht.2, fun h => (B.retained ht.1).2 h.1⟩
  defined t ht := by
    have hgood : (t : ℝ) ∈ D \ B.exceptional := ⟨hWD ht.1, fun he => ht.2 ⟨he, ht.1⟩⟩
    exact ⟨⟨(B.defined hgood).1, ht.1⟩, ⟨(B.defined hgood).2, ht.1⟩⟩
  coupling t := B.coupling ⟨t, hWD t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  isCoupling t := B.isCoupling ⟨t, hWD t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩
  volume_le := (measure_mono inter_subset_left).trans B.volume_le
  kernel_cost_le s t hst := B.kernel_cost_le
    ⟨s, hWD s.2.1, fun he => s.2.2 ⟨he, s.2.1⟩⟩ ⟨t, hWD t.2.1, fun he => t.2.2 ⟨he, t.2.1⟩⟩ hst

/-- Shrinking the common ambient window of two restricted pairs to a measurable subwindow, and
cutting the retained set by it, cannot increase their intrinsic distance. -/
theorem fDistance_restrict_le_of_subset (P : MetricFlowPair.{u} I₁) (Q : MetricFlowPair.{u} I₂)
    (h₁ : D ⊆ I₁) (h₂ : D ⊆ I₂) (hWD : W ⊆ D) (hW : MeasurableSet W) (J : Set ℝ) :
    fDistance (P.restrict (hWD.trans h₁)) (Q.restrict (hWD.trans h₂)) (J ∩ W) ≤
      fDistance (P.restrict h₁) (Q.restrict h₂) J :=
  le_fDistance _ _ J fun C _ => MetricFlow.Correspondence.le_fDistanceWithin fun _ B =>
    fDistance_le_of_comparison _ _ _ (cutBinaryWindow h₁ h₂ hWD C)
      (cutBinaryWindowComparison h₁ h₂ hWD hW B)
end Bamler.MetricFlowPair

namespace Bamler.MetricFlow
open MetricFlowPair
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t₀ : I) (x₀ : F.Slice t₀)

/-- The ambient domains of the rescaled pairs of the past of `x₀` along a sequence of scales,
with the tangent domain `(-∞, 0]` at the limit index. -/
def tangentDomains (scale : ℕ → ℝ≥0) : Option ℕ → Set ℝ
  | none => Iic 0
  | some k => parabolicTimes (I ∩ Iic (t₀ : ℝ)) (scale k) (-((scale k : ℝ) ^ 2 * t₀))

/-- The rescaled pairs of the past of `x₀` along a sequence of nonzero scales, with a given pair
over `(-∞, 0]` at the limit index. -/
def tangentFamily (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0)
    [∀ k, NeZero (scale k)] : ∀ o, MetricFlowPair.{u} (tangentDomains t₀ scale o)
  | none => Q
  | some k => F.rescaledPointedPair t₀ x₀ (scale k)

variable {F t₀ x₀}

/-- The core of journal Remark 6.23: if, for every depth `T`, the window `[t₀ - T/λ_k², t₀]`
eventually lies in the time domain, convergence along the scales in the sense of journal
Definition 6.22 is convergence on compact time-intervals within ONE complete separable
correspondence of the rescaled pairs over `(-∞, 0]` containing the entire actual domain of `Q`
(journal Theorem 6.6). No condition on the scales themselves is needed. -/
theorem IsTangentFlowAlong.exists_convergesWithinOnCompacts_of_eventually_window
    {Q : MetricFlowPair.{u} (Iic 0)} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (h : F.IsTangentFlowAlong t₀ x₀ Q scale)
    (hW : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Icc ((t₀ : ℝ) - T / (scale k : ℝ) ^ 2) t₀ ⊆ I) :
    ∃ C : Correspondence.{u, u} (fun o => (tangentFamily F t₀ x₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧ ConvergesWithinOnCompacts (tangentFamily F t₀ x₀ Q scale) C ∅ := by
  have key : ∀ (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop,
      ∃ h : Icc a b ⊆ tangentDomains t₀ scale (some n),
        fDistance ((F.rescaledPointedPair t₀ x₀ (scale n)).restrict h) (Q.restrict hab)
          (∅ ∩ Icc a b) < ε := by
    intro a b hab ε hε
    set T : ℝ := max 1 (-a)
    have hT : 0 < T := lt_max_of_lt_left one_pos
    have hab' : Icc a b ⊆ Icc (-T) 0 := fun t ht' =>
      ⟨(neg_le.mpr (le_max_right _ _)).trans ht'.1, hab ht'⟩
    filter_upwards [hW T hT, (h.2.1 T hT).eventually (gt_mem_nhds hε)] with k hk hdist
    have habW : Icc a b ⊆ tangentWindow I t₀ (scale k) T :=
      (tangentWindow_eq_Icc (c := scale k) hk).symm ▸ hab'
    refine ⟨habW.trans (tangentWindow_subset_domain I t₀ (scale k) T), ?_⟩
    exact (fDistance_restrict_le_of_subset (F.rescaledPointedPair t₀ x₀ (scale k)) Q
      (tangentWindow_subset_domain I t₀ (scale k) T) (tangentWindow_subset_Iic I t₀ (scale k) T)
      habW measurableSet_Icc ∅).trans_lt hdist
  obtain ⟨C, hc, hs, ht, hconv⟩ := exists_convergesWithinOnCompacts_increasing
    (tangentFamily F t₀ x₀ Q scale) (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected)
    (fun _ => ∅) monotone_const (fun _ a b hab ε hε => key a b hab ε hε)
  exact ⟨C, hc, hs, ht, hconv 0⟩

/-- Journal Remark 6.23 for tangent flows: if the time domain contains a left neighbourhood
`(t₀ - δ, t₀]` of `t₀`, convergence along scales tending to infinity is convergence on compact
time-intervals within ONE complete separable correspondence over `(-∞, 0]` (journal
Theorem 6.6). -/
theorem IsTangentFlowAlong.exists_convergesWithinOnCompacts {Q : MetricFlowPair.{u} (Iic 0)}
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)] (h : F.IsTangentFlowAlong t₀ x₀ Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (hI : Ioc ((t₀ : ℝ) - δ) t₀ ⊆ I) :
    ∃ C : Correspondence.{u, u} (fun o => (tangentFamily F t₀ x₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧ ConvergesWithinOnCompacts (tangentFamily F t₀ x₀ Q scale) C ∅ := by
  refine h.exists_convergesWithinOnCompacts_of_eventually_window fun T _ => ?_
  have hsmall : ∀ᶠ k in atTop, T / (scale k : ℝ) ^ 2 < δ :=
    (((tendsto_pow_atTop two_ne_zero).comp hscale).const_div_atTop T).eventually
      (gt_mem_nhds hδ)
  filter_upwards [hsmall] with k hk
  exact fun t ht' => hI ⟨by linarith [ht'.1], ht'.2⟩

/-- Journal Remark 6.23 for tangent flows at infinity: if the time domain contains the whole past
`(-∞, t₀]`, convergence along ANY scales (in particular along scales tending to zero) is
convergence on compact time-intervals within ONE complete separable correspondence over
`(-∞, 0]` (journal Theorem 6.6). -/
theorem IsTangentFlowAlong.exists_convergesWithinOnCompacts_of_Iic_subset
    {Q : MetricFlowPair.{u} (Iic 0)} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (h : F.IsTangentFlowAlong t₀ x₀ Q scale) (hI : Iic (t₀ : ℝ) ⊆ I) :
    ∃ C : Correspondence.{u, u} (fun o => (tangentFamily F t₀ x₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧ ConvergesWithinOnCompacts (tangentFamily F t₀ x₀ Q scale) C ∅ :=
  h.exists_convergesWithinOnCompacts_of_eventually_window fun _ _ =>
    Filter.Eventually.of_forall fun _ _ ht' => hI ht'.2
end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow

section Family

/-- The ambient domains of rescalings `R_n^{-t₀,λ_n}` of pairs over ambient time sets `K n`, with
the tangent domain `(-∞, 0]` at the limit index. -/
def rescaledPairDomains (K : ℕ → Set ℝ) (t₀ : ℝ) (c : ℕ → ℝ≥0) : Option ℕ → Set ℝ
  | none => Iic 0
  | some n => parabolicTimes (K n) (c n) (-((c n : ℝ) ^ 2 * t₀))

/-- The rescalings `R_n^{-t₀,λ_n}` of pairs over ambient time sets `K n`, with a given pair over
`(-∞, 0]` at the limit index. -/
def rescaledPairFamily {K : ℕ → Set ℝ} (R : ∀ n, MetricFlowPair.{u} (K n)) (t₀ : ℝ)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℕ → ℝ≥0) [∀ n, NeZero (c n)] :
    ∀ o, MetricFlowPair.{u} (rescaledPairDomains K t₀ c o)
  | none => Q
  | some n => (R n).shiftRescale t₀ (c n)

end Family

variable {K : Set ℝ} {R : MetricFlowPair.{u} K} {t₀ : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]

/-- The core of journal Remark 6.23 for a pair `R` over an ambient time set `K`: if, for every
depth `T`, the AMBIENT window `[t₀ - T/λ_k², t₀]` eventually lies in `K`, tangent convergence of
the rescalings of `R` is convergence on compact time-intervals within ONE complete separable
correspondence of the rescalings over `(-∞, 0]` containing the entire actual domain of `Q`
(journal Theorem 6.6). The actual times of `R` need not contain any interval. -/
theorem IsPastTangentAlong.exists_convergesWithinOnCompacts_of_eventually_window
    (h : R.IsPastTangentAlong t₀ Q scale)
    (hW : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Icc (t₀ - T / (scale k : ℝ) ^ 2) t₀ ⊆ K) :
    ∃ C : Correspondence.{u, u}
        (fun o => (rescaledPairFamily (fun _ => R) t₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧
      ConvergesWithinOnCompacts (rescaledPairFamily (fun _ => R) t₀ Q scale) C ∅ := by
  have key : ∀ (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) (ε : ℝ≥0∞), 0 < ε → ∀ᶠ n in atTop,
      ∃ h : Icc a b ⊆ rescaledPairDomains (fun _ => K) t₀ scale (some n),
        fDistance ((R.shiftRescale t₀ (scale n)).restrict h) (Q.restrict hab)
          (∅ ∩ Icc a b) < ε := by
    intro a b hab ε hε
    set T : ℝ := max 1 (-a)
    have hT : 0 < T := lt_max_of_lt_left one_pos
    have hab' : Icc a b ⊆ Icc (-T) 0 := fun t ht' =>
      ⟨(neg_le.mpr (le_max_right _ _)).trans ht'.1, hab ht'⟩
    filter_upwards [hW T hT, (h.2.1 T hT).eventually (gt_mem_nhds hε)] with k hk hdist
    have habW : Icc a b ⊆ pastWindow K t₀ (scale k) T :=
      (pastWindow_eq_Icc (c := scale k) hk).symm ▸ hab'
    refine ⟨habW.trans (pastWindow_subset_domain K t₀ (scale k) T), ?_⟩
    exact (fDistance_restrict_le_of_subset (R.shiftRescale t₀ (scale k)) Q
      (pastWindow_subset_domain K t₀ (scale k) T) (pastWindow_subset_Iic K t₀ (scale k) T)
      habW measurableSet_Icc ∅).trans_lt hdist
  obtain ⟨C, hc, hs, ht, hconv⟩ := exists_convergesWithinOnCompacts_increasing
    (rescaledPairFamily (fun _ => R) t₀ Q scale) (ordConnected_Iic : (Iic (0 : ℝ)).OrdConnected)
    (fun _ => ∅) monotone_const (fun _ a b hab ε hε => key a b hab ε hε)
  exact ⟨C, hc, hs, ht, hconv 0⟩

/-- **Journal Remark 6.23** for a pair `R` over an INTERVAL ambient time set `K ∋ t₀`: tangent
convergence of the rescalings of `R` along ANY scales is convergence on compact time-intervals
within ONE complete separable correspondence over `(-∞, 0]` (journal Theorem 6.6). No window or
scale hypothesis is needed: the density condition forces the ambient windows. -/
theorem IsPastTangentAlong.exists_convergesWithinOnCompacts (h : R.IsPastTangentAlong t₀ Q scale)
    (hK : K.OrdConnected) (ht₀ : t₀ ∈ K) :
    ∃ C : Correspondence.{u, u}
        (fun o => (rescaledPairFamily (fun _ => R) t₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧
      ConvergesWithinOnCompacts (rescaledPairFamily (fun _ => R) t₀ Q scale) C ∅ :=
  h.exists_convergesWithinOnCompacts_of_eventually_window (h.eventually_Icc_subset hK ht₀)

/-- **Journal Remark 6.23 for tangent flows of metric flow pairs over intervals.** For a point
`x₀ ∈ 𝒳_{t₀}` of a metric flow pair over an interval `I`, convergence of the rescaled pairs of
the past of `x₀` along ANY scales in the sense of Definition 6.22 is convergence on compact
time-intervals within ONE complete separable correspondence over `(-∞, 0]` containing the entire
actual domain of `Q` (journal Theorem 6.6). The actual times of the pair are only conull in `I`
and need not contain any interval. -/
theorem IsTangentFlowAlong.exists_convergesWithinOnCompacts {I : Set ℝ} {P : MetricFlowPair.{u} I}
    {t₀ : P.times} {x₀ : P.flow.Slice t₀} (h : P.IsTangentFlowAlong t₀ x₀ Q scale)
    (hI : I.OrdConnected) :
    ∃ C : Correspondence.{u, u}
        (fun o => (rescaledPairFamily (fun _ => P.pointedPast t₀ x₀) t₀ Q scale o).flow) (Iic 0),
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
      C.times none = Q.times ∧
      ConvergesWithinOnCompacts (rescaledPairFamily (fun _ => P.pointedPast t₀ x₀) t₀ Q scale)
        C ∅ :=
  IsPastTangentAlong.exists_convergesWithinOnCompacts h (hI.inter ordConnected_Iic)
    ⟨P.subset t₀.2, mem_Iic.mpr le_rfl⟩

end Bamler.MetricFlowPair
