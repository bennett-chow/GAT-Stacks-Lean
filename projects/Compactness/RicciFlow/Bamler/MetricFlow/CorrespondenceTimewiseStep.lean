/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceExtensionAccuracy
import RicciFlow.Bamler.MetricFlow.CorrespondenceTopStripModels
/-! # One accuracy step through a fixed extension, on the whole ambient interval

This module packages the depth-restricted journal Lemma 7.9 step
(`Bamler.MetricFlowPair.exists_threshold_for_extension_comparisons_on_past_window`) in the
form used by the time-wise convergence theorem (journal Theorem 7.7). An old correspondence
`C` on a set `B` of retained times is extended, ONCE, to an exact near-minimal extension `E`
on a larger set `A`, using a monotone forward selector `σ : A → B`; `E` is further extended to
an ambient correspondence `Ê` over the whole interval `I`. Those choices precede every
accuracy parameter and every good set. For every later good set `G ⊆ A` on which the
selector rounds forward into a prescribed past window with small time and mean increments,
every old comparison of small radius yields an actual comparison in the same `Ê`, retaining
`G ∪ B`, whose exceptional set is exactly `(I \ A) ∪ (A \ (G ∪ B))`.

The threshold depends only on `H, V`, the normalized past depth `L`, the top gap and the
accuracy; the unrestricted depth-free source threshold is not asserted.

A second form adds the retained terminal strip (P-C's three-branch step
`exists_threshold_for_extension_comparisons_on_past_window_or_top_strip_split`): a terminal
threshold `δT`, depending only on `H, V`, the terminal mass profile and the accuracy, is chosen
first, and new good times within `δT r²` of a retained supremum may round ANYWHERE between
themselves and the supremum. No top gap is then needed near a retained supremum.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal
universe u v w

namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B J : Set ℝ}

/-- Restrict an actual comparison to a smaller ambient set consisting of retained times.
No time of the smaller ambient set is exceptional and every coupling is the original one. -/
def AdmissibleComparison.restrictRetained {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (hBA : B ⊆ A) (hBJ : B ⊆ J) :
    (C.restrictTime hBA).AdmissibleComparison i j μ ν B r where
  positive := D.positive
  exceptional := ∅
  measurable_exceptional := nullMeasurableSet_empty
  exceptional_subset := empty_subset _
  retained t ht := ⟨ht, notMem_empty t⟩
  defined t ht :=
    ⟨⟨(D.defined (D.retained (hBJ ht.1))).1, ht.1⟩, ⟨(D.defined (D.retained (hBJ ht.1))).2, ht.1⟩⟩
  coupling t := D.coupling ⟨t, D.retained (hBJ t.2.1)⟩
  isCoupling t := D.isCoupling ⟨t, D.retained (hBJ t.2.1)⟩
  volume_le := by
    rw [measure_empty]
    exact zero_le
  kernel_cost_le s t hst :=
    D.kernel_cost_le ⟨s, D.retained (hBJ s.2.1)⟩ ⟨t, D.retained (hBJ t.2.1)⟩ hst

/-- The restriction to retained times has no exceptional time. -/
@[simp] theorem AdmissibleComparison.restrictRetained_exceptional
    {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (hBA : B ⊆ A) (hBJ : B ⊆ J) :
    (D.restrictRetained hBA hBJ).exceptional = ∅ := rfl

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- **One accuracy step through a fixed extension, on the whole interval.** One threshold
`δ`, depending only on `H, V, L, gap, ε`, is chosen before all intervals, scales, pairs, old
correspondences, extensions, selectors, good sets and comparisons. Let `E` be an exact
extension of `C` from `B` to `A`, near-minimal with respect to a monotone forward selector
`σ : A → B` fixing `B`, and let `Ê` over `I` restrict to `E`. If on the new times of a good
set `G ⊆ A` the selector rounds forward by at most `δ r²` into the past window, with mean
increments at most `δ r`, and the two leftover time sets are measurable with total volume
at most `(ε r)²`, then every old comparison of radius at most `δ r` retaining `B` yields an
actual comparison in `Ê` of radius `ε r`, retaining `G ∪ B`, whose exceptional set is
exactly `(I \ A) ∪ (A \ (G ∪ B))`. -/
theorem exists_threshold_for_ambient_comparisons_on_past_window
    (H V L : NNReal) {gap ε : ℝ} (hgap : 0 < gap) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        {b : ℝ → ℝ} (P : Bool → MetricFlowPair.{u} I)
        (hP : ∀ i, (P i).CompactnessBounds I H V b r)
        {A B G : Set ℝ} (hAI : A ⊆ I) (hBA : B ⊆ A) (_hGA : G ⊆ A)
        (C : Correspondence.{u, v} (fun i => (P i).flow) B) (hC : C.IsFullyDefinedOn B)
        (E : Correspondence.{u, v} (fun i => (P i).flow) A) (hE : E.IsFullyDefinedOn A)
        (_hold : E.restrictTime hBA = C)
        (Ehat : Correspondence.{u, v} (fun i => (P i).flow) I)
        (_hEhat : Ehat.restrictTime hAI = E)
        (σ : A → B) (_hσ : Monotone σ) (hge : ∀ t : A, (t : ℝ) ≤ σ t)
        (_hfix : ∀ t : A, (t : ℝ) ∈ B → (σ t : ℝ) = t),
        (∀ t : (A \ B : Set ℝ), ∃ e : C.Space (σ ⟨t, t.2.1⟩) → E.Space ⟨t, t.2.1⟩,
          Isometry e ∧ ∀ i : Bool, ∀ f : Metric.CommonEmbedding
              ((P i).flow.Slice ⟨t, (hP i).fully (hAI t.2.1)⟩)
              ((P i).flow.Slice ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩),
            (∫⁻ y, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2.1⟩ x)
              (e (C.embedding i ⟨σ ⟨t, t.2.1⟩, hC i (σ ⟨t, t.2.1⟩).2⟩ y))
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI t.2.1)⟩
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
              ∂((P i).conjugate.probability
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) ≤
            (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI t.2.1)⟩
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
              ∂((P i).conjugate.probability
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) +
              ENNReal.ofReal (Real.sqrt ((σ ⟨t, t.2.1⟩ : ℝ) - t))) →
        (∀ t : A, (t : ℝ) ∈ G → (t : ℝ) ∉ B → (σ t : ℝ) - t ≤ δ * r ^ 2) →
        (∀ t : A, (t : ℝ) ∈ G → (t : ℝ) ∉ B →
          sSup I - (L : ℝ) * r ^ 2 ≤ σ t ∧ (σ t : ℝ) ≤ sSup I - gap * r ^ 2) →
        (∀ t : A, (t : ℝ) ∈ G → (t : ℝ) ∉ B → ∀ i : Bool,
          (P i).conjugate.meanDistance ⟨σ t, (hP i).fully (hAI (hBA (σ t).2))⟩ -
            (P i).conjugate.meanDistance ⟨t, (hP i).fully (hAI t.2)⟩ ≤ δ * r) →
        NullMeasurableSet (A \ (G ∪ B)) volume → NullMeasurableSet (I \ A) volume →
        volume (I \ A) + volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (_D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δ * r →
          ∃ D' : Ehat.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = (I \ A) ∪ (A \ (G ∪ B)) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_threshold_for_extension_comparisons_on_past_window.{u, v} H V L hgap hε
  refine ⟨δ, hδ, ?_⟩
  intro I hI hbounded r hr b P hP A B G hAI hBA hGA C hC E hE hold Ehat hEhat σ hσ hge hfix
    hnear htime hwin hmean hmeas hmeasI hvol ρ D hρ
  subst hEhat
  have hGBA : G ∪ B ⊆ A := union_subset hGA hBA
  have hG (t : (G ∪ B : Set ℝ)) (ht : (t : ℝ) ∉ B) : (t : ℝ) ∈ G := t.2.resolve_right ht
  obtain ⟨D', hex, -⟩ := hacc hI hbounded hr P hP hAI hBA hGA C hC (Ehat.restrictTime hAI)
    (hE.mono hGBA) hold (fun t => σ ⟨t, hGBA t.2⟩) (fun _ _ hst => hσ hst)
    (fun t => hge ⟨t, hGBA t.2⟩) (fun t ht => hfix ⟨t, hGBA t.2⟩ ht)
    (fun t ht => hnear ⟨t, hGBA t.2, ht⟩)
    (fun t ht => htime ⟨t, hGBA t.2⟩ (hG t ht) ht)
    (fun t ht => hwin ⟨t, hGBA t.2⟩ (hG t ht) ht)
    (fun t ht i => hmean ⟨t, hGBA t.2⟩ (hG t ht) ht i) hmeas (le_add_self.trans hvol) D hρ
  refine ⟨D'.enlargeAmbientTime hAI hmeasI le_rfl (by rw [hex]; exact hvol), ?_⟩
  change (I \ A) ∪ D'.exceptional = (I \ A) ∪ (A \ (G ∪ B))
  rw [hex]

/-- **One accuracy step through a fixed extension, with a retained terminal strip.** A terminal
threshold `δT`, depending only on `H, V`, the terminal mass profile `b` and `ε`, is chosen first;
then for every depth `L` and gap `gap` a window threshold `δ ≤ δT`; both precede all intervals,
scales, pairs, old correspondences, extensions, selectors, good sets and comparisons. With the
data of `exists_threshold_for_ambient_comparisons_on_past_window`, suppose every new time of the
good set either rounds into the past window (time and mean increments controlled by `δ`), or
lies within `δT r²` of a retained supremum with both mean increments to the supremum, from the
time and from its rounded time, at most `δT r`. Then every old comparison of radius at most
`δT r` retaining `B` yields an actual comparison in `Ehat` of radius `ε r`, retaining `G ∪ B`,
whose exceptional set is exactly `(I \ A) ∪ (A \ (G ∪ B))`. -/
theorem exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip
    (H V : NNReal) (b : ℝ → ℝ) (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δT : ℝ, 0 < δT ∧ ∀ (L : NNReal) {gap : ℝ}, 0 < gap → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δT ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        (P : Bool → MetricFlowPair.{u} I)
        (hP : ∀ i, (P i).CompactnessBounds I H V b r)
        {A B G : Set ℝ} (hAI : A ⊆ I) (hBA : B ⊆ A) (_hGA : G ⊆ A)
        (C : Correspondence.{u, v} (fun i => (P i).flow) B) (hC : C.IsFullyDefinedOn B)
        (E : Correspondence.{u, v} (fun i => (P i).flow) A) (hE : E.IsFullyDefinedOn A)
        (_hold : E.restrictTime hBA = C)
        (Ehat : Correspondence.{u, v} (fun i => (P i).flow) I)
        (_hEhat : Ehat.restrictTime hAI = E)
        (σ : A → B) (_hσ : Monotone σ) (hge : ∀ t : A, (t : ℝ) ≤ σ t)
        (_hfix : ∀ t : A, (t : ℝ) ∈ B → (σ t : ℝ) = t),
        (∀ t : (A \ B : Set ℝ), ∃ e : C.Space (σ ⟨t, t.2.1⟩) → E.Space ⟨t, t.2.1⟩,
          Isometry e ∧ ∀ i : Bool, ∀ f : Metric.CommonEmbedding
              ((P i).flow.Slice ⟨t, (hP i).fully (hAI t.2.1)⟩)
              ((P i).flow.Slice ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩),
            (∫⁻ y, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2.1⟩ x)
              (e (C.embedding i ⟨σ ⟨t, t.2.1⟩, hC i (σ ⟨t, t.2.1⟩).2⟩ y))
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI t.2.1)⟩
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
              ∂((P i).conjugate.probability
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) ≤
            (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI t.2.1)⟩
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
              ∂((P i).conjugate.probability
                ⟨σ ⟨t, t.2.1⟩, (hP i).fully (hAI (hBA (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) +
              ENNReal.ofReal (Real.sqrt ((σ ⟨t, t.2.1⟩ : ℝ) - t))) →
        (∀ t : A, (t : ℝ) ∈ G → (t : ℝ) ∉ B →
          ((σ t : ℝ) - t ≤ δ * r ^ 2 ∧
            (sSup I - (L : ℝ) * r ^ 2 ≤ σ t ∧ (σ t : ℝ) ≤ sSup I - gap * r ^ 2) ∧
            ∀ i : Bool,
              (P i).conjugate.meanDistance ⟨σ t, (hP i).fully (hAI (hBA (σ t).2))⟩ -
                (P i).conjugate.meanDistance ⟨t, (hP i).fully (hAI t.2)⟩ ≤ δ * r) ∨
          (∃ hT : sSup I ∈ I, sSup I - (t : ℝ) ≤ δT * r ^ 2 ∧
            ∀ i : Bool,
              (P i).conjugate.meanDistance ⟨sSup I, (hP i).fully hT⟩ -
                (P i).conjugate.meanDistance ⟨t, (hP i).fully (hAI t.2)⟩ ≤ δT * r ∧
              (P i).conjugate.meanDistance ⟨sSup I, (hP i).fully hT⟩ -
                (P i).conjugate.meanDistance ⟨σ t, (hP i).fully (hAI (hBA (σ t).2))⟩ ≤
                  δT * r)) →
        NullMeasurableSet (A \ (G ∪ B)) volume → NullMeasurableSet (I \ A) volume →
        volume (I \ A) + volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (_D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δT * r →
          ∃ D' : Ehat.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = (I \ A) ∪ (A \ (G ∪ B)) := by
  obtain ⟨δT, hδT, hsplit⟩ :=
    exists_threshold_for_extension_comparisons_on_past_window_or_top_strip_split.{u, v}
      H V b hb hε
  refine ⟨δT, hδT, fun L gap hgap => ?_⟩
  obtain ⟨δ, hδ, hδδT, hacc⟩ := hsplit L hgap
  refine ⟨δ, hδ, hδδT, ?_⟩
  intro I hI hbounded r hr P hP A B G hAI hBA hGA C hC E hE hold Ehat hEhat σ hσ hge hfix
    hnear hcase hmeas hmeasI hvol ρ D hρ
  subst hEhat
  have hGBA : G ∪ B ⊆ A := union_subset hGA hBA
  have hG (t : (G ∪ B : Set ℝ)) (ht : (t : ℝ) ∉ B) : (t : ℝ) ∈ G := t.2.resolve_right ht
  obtain ⟨D', hex, -⟩ := hacc hI hbounded hr P hP hAI hBA hGA C hC (Ehat.restrictTime hAI)
    (hE.mono hGBA) hold (fun t => σ ⟨t, hGBA t.2⟩) (fun _ _ hst => hσ hst)
    (fun t => hge ⟨t, hGBA t.2⟩) (fun t ht => hfix ⟨t, hGBA t.2⟩ ht)
    (fun t ht => hnear ⟨t, hGBA t.2, ht⟩)
    (fun t ht => (hcase ⟨t, hGBA t.2⟩ (hG t ht) ht).imp id Or.inr) hmeas
    (le_add_self.trans hvol) D hρ
  refine ⟨D'.enlargeAmbientTime hAI hmeasI le_rfl (by rw [hex]; exact hvol), ?_⟩
  change (I \ A) ∪ D'.exceptional = (I \ A) ∪ (A \ (G ∪ B))
  rw [hex]

end Bamler.MetricFlowPair
