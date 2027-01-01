/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceExtensionAccuracy
/-! # Nearby models inside a retained terminal strip

With one fixed dense sampler, a new time `t` just below a retained top `T = sSup I ∈ I`
rounds to a sample `s ∈ [t, T]` strictly inside the terminal strip, where neither the
past-window models (no positive gap) nor the terminal models (`s ≠ T`) apply directly.
Gluing the terminal models for `(t, T)` and `(s, T)` along the slice at `T` bounds the
canonical cost of `(t, s)` by the sum of the two terminal costs: the distribution at `s`
is the backward mixture of the distribution at `T`, and the rows from `T` to `t` are the
rows from `s` to `t` mixed along the rows from `T` to `s`. The resulting threshold
depends only on `H, V`, the terminal mass profile `b` and the accuracy; there is no gap
and no past depth. A comparison theorem with a top-strip branch follows, in the top-split
order of `exists_eventual_finite_nearby_models`.
-/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v
namespace Bamler.MetricFlow

/-- Gluing two spatial models through a common later slice. For times `t ≤ s ≤ T`
and common embeddings of the slices at `t` and at `s` with the slice at `T`, the slices
at `t` and `s` have a common embedding whose canonical cost is at most the sum of the two
canonical costs to `T`. -/
theorem ConjugateHeatFlow.exists_canonical_cost_le_add_via_later_slice
    {I : Set ℝ} {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow) {t s T : I}
    (hts : t ≤ s) (hsT : s ≤ T)
    (e₁ : Metric.CommonEmbedding (F.Slice t) (F.Slice T))
    (e₂ : Metric.CommonEmbedding (F.Slice s) (F.Slice T)) :
    ∃ g : Metric.CommonEmbedding (F.Slice t) (F.Slice s),
      (∫⁻ y, ∫⁻ x, edist (g.left x) (g.right y) ∂F.kernel t s hts y
        ∂(μ.probability s : Measure (F.Slice s))) ≤
      (∫⁻ z, ∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t T (hts.trans hsT) z
        ∂(μ.probability T : Measure (F.Slice T))) +
      (∫⁻ z, ∫⁻ y, edist (e₂.left y) (e₂.right z) ∂F.kernel s T hsT z
        ∂(μ.probability T : Measure (F.Slice T))) := by
  obtain ⟨g, i, j, hi, hj, hgl, hgr, hcomm⟩ := e₁.exists_amalgam e₂.swap
  refine ⟨g, ?_⟩
  have hpt (x : F.Slice t) (y : F.Slice s) (z : F.Slice T) :
      edist (g.left x) (g.right y) ≤
        edist (e₁.left x) (e₁.right z) + edist (e₂.left y) (e₂.right z) := by
    have h1 : g.left x = i (e₁.left x) := congrFun hgl x
    have h2 : g.right y = j (e₂.swap.right y) := congrFun hgr y
    have h3 : i (e₁.right z) = j (e₂.swap.left z) := congrFun hcomm z
    have h4 : edist (j (e₂.swap.left z)) (j (e₂.swap.right y)) =
        edist (e₂.left y) (e₂.right z) :=
      (hj.edist_eq _ _).trans (edist_comm (e₂.right z) (e₂.left y))
    rw [h1, h2]
    calc edist (i (e₁.left x)) (j (e₂.swap.right y))
        ≤ edist (i (e₁.left x)) (i (e₁.right z)) +
            edist (i (e₁.right z)) (j (e₂.swap.right y)) := edist_triangle _ _ _
      _ = edist (e₁.left x) (e₁.right z) + edist (e₂.left y) (e₂.right z) := by
          rw [hi.edist_eq, h3, h4]
  have hgm : Measurable (fun y : F.Slice s =>
      ∫⁻ x, edist (g.left x) (g.right y) ∂F.kernel t s hts y) :=
    ((g.isometry_left.continuous.comp continuous_snd).edist
      (g.isometry_right.continuous.comp continuous_fst)).measurable.lintegral_kernel_prod_right
  have hm₁ : Measurable (fun z : F.Slice T =>
      ∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t T (hts.trans hsT) z) :=
    ((e₁.isometry_left.continuous.comp continuous_snd).edist
      (e₁.isometry_right.continuous.comp continuous_fst)).measurable.lintegral_kernel_prod_right
  have hinner (z : F.Slice T) :
      (∫⁻ y, ∫⁻ x, edist (g.left x) (g.right y) ∂F.kernel t s hts y ∂F.kernel s T hsT z) ≤
        (∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t T (hts.trans hsT) z) +
          ∫⁻ y, edist (e₂.left y) (e₂.right z) ∂F.kernel s T hsT z := by
    have ha : Measurable (fun x : F.Slice t => edist (e₁.left x) (e₁.right z)) :=
      (e₁.isometry_left.continuous.edist continuous_const).measurable
    have hcomp : (∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t T (hts.trans hsT) z) =
        ∫⁻ y, ∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t s hts y ∂F.kernel s T hsT z := by
      rw [← F.kernel_comp t s T hts hsT, Kernel.lintegral_comp _ _ _ ha]
    have hbm : Measurable (fun y : F.Slice s =>
        ∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t s hts y) :=
      ha.lintegral_kernel
    calc (∫⁻ y, ∫⁻ x, edist (g.left x) (g.right y) ∂F.kernel t s hts y ∂F.kernel s T hsT z)
        ≤ ∫⁻ y, ((∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t s hts y) +
            edist (e₂.left y) (e₂.right z)) ∂F.kernel s T hsT z := by
          refine lintegral_mono fun y => ?_
          calc (∫⁻ x, edist (g.left x) (g.right y) ∂F.kernel t s hts y)
              ≤ ∫⁻ x, (edist (e₁.left x) (e₁.right z) + edist (e₂.left y) (e₂.right z))
                  ∂F.kernel t s hts y := lintegral_mono fun x => hpt x y z
            _ = _ := by
                rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
                  mul_one]
      _ = _ := by rw [lintegral_add_left hbm, hcomp]
  rw [μ.reproduction s T hsT, Measure.lintegral_bind (F.kernel s T hsT).aemeasurable
    hgm.aemeasurable]
  calc _ ≤ ∫⁻ z, ((∫⁻ x, edist (e₁.left x) (e₁.right z) ∂F.kernel t T (hts.trans hsT) z) +
          ∫⁻ y, edist (e₂.left y) (e₂.right z) ∂F.kernel s T hsT z)
          ∂(μ.probability T : Measure (F.Slice T)) := lintegral_mono hinner
    _ = _ := lintegral_add_left hm₁ _

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- Actual nearby models inside a retained terminal strip. One threshold `δ`, depending
only on `H, V`, the terminal mass profile `b` and `ε`, is chosen before all intervals,
scales and controlled pairs. For times `t ≤ s ≤ sSup I ∈ I` with `sSup I - t ≤ δ r²` and
both mean increments to the terminal time at most `δ r`, the slices at `t` and `s` have
an actual common embedding of canonical cost at most `ε r`. No gap or depth occurs. -/
theorem exists_nearby_models_in_top_strip (H V : NNReal) (b : ℝ → ℝ)
    (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} {r : ℝ} (_hr : 0 < r) (P : MetricFlowPair.{u} I)
        (hP : P.CompactnessBounds I H V b r) (hT : sSup I ∈ I)
        (t s : I) (hts : t ≤ s) (_hs : (s : ℝ) ≤ sSup I),
        sSup I - (t : ℝ) ≤ δ * r ^ 2 →
        P.conjugate.meanDistance ⟨sSup I, hP.fully hT⟩ -
          P.conjugate.meanDistance ⟨t, hP.fully t.2⟩ ≤ δ * r →
        P.conjugate.meanDistance ⟨sSup I, hP.fully hT⟩ -
          P.conjugate.meanDistance ⟨s, hP.fully s.2⟩ ≤ δ * r →
        ∃ e : Metric.CommonEmbedding (P.flow.Slice ⟨t, hP.fully t.2⟩)
            (P.flow.Slice ⟨s, hP.fully s.2⟩),
          (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
            ∂P.flow.kernel ⟨t, hP.fully t.2⟩ ⟨s, hP.fully s.2⟩ hts y
            ∂(P.conjugate.probability ⟨s, hP.fully s.2⟩ :
              Measure (P.flow.Slice ⟨s, hP.fully s.2⟩))) ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, hterm⟩ :=
    exists_nearby_models_at_terminal.{u} H V b hb (show 0 < ε / 2 by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro I r hr P hP hT t s hts hs htime hmt hms
  have htT : (t : ℝ) ≤ sSup I := (show (t : ℝ) ≤ s from hts).trans hs
  obtain ⟨e₁, he₁⟩ := hterm hr P hP hT t htT htime hmt
  obtain ⟨e₂, he₂⟩ := hterm hr P hP hT s hs
    ((sub_le_sub_left (show (t : ℝ) ≤ s from hts) _).trans htime) hms
  obtain ⟨g, hg⟩ := P.conjugate.exists_canonical_cost_le_add_via_later_slice
    (t := ⟨t, hP.fully t.2⟩) (s := ⟨s, hP.fully s.2⟩) (T := ⟨sSup I, hP.fully hT⟩)
    hts hs e₁ e₂
  refine ⟨g, hg.trans ((add_le_add he₁ he₂).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Journal Lemma7.9 with three kinds of rounding, in the top-split order. A terminal
threshold `δT`, depending only on `H, V`, the terminal mass profile `b` and `ε`, is
chosen first; then for every depth `L` and gap `gap` a window threshold `δ ≤ δT`. Every
good new time `t` either rounds into the past window (gap `δ r²`, mean increments
`δ r`), or rounds exactly to `sSup I` (gap `δT r²`, mean increment `δT r`), or lies in
the retained terminal strip `sSup I - t ≤ δT r²` with its rounded time ANYWHERE in
`[t, sSup I]` and both mean increments to `sSup I`, from `t` and from the rounded time,
at most `δT r`. Every old comparison of radius at most `δT r` retaining `B` then yields
the conclusion of `exists_threshold_for_extension_comparisons_on_past_window`. A
least-future selector into one fixed dense sampler therefore needs no gap at the top. -/
theorem exists_threshold_for_extension_comparisons_on_past_window_or_top_strip_split
    (H V : NNReal) (b : ℝ → ℝ) (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δT : ℝ, 0 < δT ∧ ∀ (L : NNReal) {gap : ℝ}, 0 < gap → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δT ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        (P : Bool → MetricFlowPair.{u} I)
        (hP : ∀ i, (P i).CompactnessBounds I H V b r)
        {A B G : Set ℝ} (hAI : A ⊆ I) (hBA : B ⊆ A) (hGA : G ⊆ A)
        (C : Correspondence.{u, v} (fun i => (P i).flow) B) (hC : C.IsFullyDefinedOn B)
        (E : Correspondence.{u, v} (fun i => (P i).flow) A)
        (hE : E.IsFullyDefinedOn (G ∪ B)) (_hold : E.restrictTime hBA = C)
        (τ : (G ∪ B : Set ℝ) → B) (_hτ : Monotone τ)
        (hge : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ≤ τ t)
        (_hfix : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∈ B → (τ t : ℝ) = t),
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
          ∃ e : C.Space (τ t) → E.Space ⟨t, union_subset hGA hBA t.2⟩, Isometry e ∧
            ∀ i : Bool, ∀ f : Metric.CommonEmbedding
              ((P i).flow.Slice ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩)
              ((P i).flow.Slice ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩),
            (∫⁻ y, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2⟩ x)
              (e (C.embedding i ⟨τ t, hC i (τ t).2⟩ y))
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩
                ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ (hge t) y
              ∂((P i).conjugate.probability ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ :
                Measure _)) ≤
            (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
              ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩
                ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ (hge t) y
              ∂((P i).conjugate.probability ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ :
                Measure _)) + ENNReal.ofReal (Real.sqrt ((τ t : ℝ) - t))) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
          ((τ t : ℝ) - t ≤ δ * r ^ 2 ∧
            (sSup I - (L : ℝ) * r ^ 2 ≤ τ t ∧ (τ t : ℝ) ≤ sSup I - gap * r ^ 2) ∧
            ∀ i : Bool,
              (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
                (P i).conjugate.meanDistance
                  ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δ * r) ∨
          ((τ t : ℝ) = sSup I ∧ sSup I - (t : ℝ) ≤ δT * r ^ 2 ∧
            ∀ i : Bool,
              (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
                (P i).conjugate.meanDistance
                  ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δT * r) ∨
          (∃ hT : sSup I ∈ I, sSup I - (t : ℝ) ≤ δT * r ^ 2 ∧
            ∀ i : Bool,
              (P i).conjugate.meanDistance ⟨sSup I, (hP i).fully hT⟩ -
                (P i).conjugate.meanDistance
                  ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δT * r ∧
              (P i).conjugate.meanDistance ⟨sSup I, (hP i).fully hT⟩ -
                (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ ≤
                  δT * r)) →
        NullMeasurableSet (A \ (G ∪ B)) volume →
        volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δT * r →
          ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = A \ (G ∪ B) ∧
            ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
              ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
                ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
              (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
                ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
                D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  obtain ⟨δS, hδS, hstrip⟩ :=
    exists_nearby_models_in_top_strip.{u} H V b hb (show 0 < ε / 8 by positivity)
  let δT := min (min δS ((ε / 8) ^ 2)) (min ((ε / 8) ^ 2 / ((H : ℝ) + 1)) (ε / 4))
  have hδT₁ : δT ≤ δS := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δT ≤ (ε / 8) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δT ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δT ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδT : 0 < δT :=
    lt_min (lt_min hδS (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨δT, hδT, fun L gap hgap => ?_⟩
  obtain ⟨δ₀, hδ₀, hd⟩ :=
    exists_nearby_models_on_past_window.{u} H V L hgap (show 0 < ε / 8 by positivity)
  refine ⟨min δ₀ δT, lt_min hδ₀ hδT, min_le_right _ _, ?_⟩
  intro I hI hbounded r hr P hP A B G hAI hBA hGA C hC E hE hold τ hτ hge hfix hnear hcase
    hmeas hvol ρ D hρ
  have hτT : ∀ t : (G ∪ B : Set ℝ), (τ t : ℝ) ≤ sSup I := fun t =>
    le_csSup hbounded (hAI (hBA (τ t).2))
  have hS : ∀ x : ℝ, x ≤ δT * r → x ≤ δS * r := fun _ h =>
    h.trans (mul_le_mul_of_nonneg_right hδT₁ hr.le)
  refine exists_extension_comparison_of_new_time_models hr hε hδT hδ₂ hδ₃ hδ₄ P hP hAI hBA
    hGA C hC E hE hold τ hτ hge hfix hnear ?_ ?_ hmeas hvol D hρ
  · intro t ht
    rcases hcase t ht with ⟨h1, -, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h2, -⟩
    · exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r))
    · rw [h1]; exact h2
    · exact (sub_le_sub_right (hτT t) _).trans h2
  · intro t ht i
    rcases hcase t ht with ⟨h1, hwin, hmean⟩ | ⟨h1, h2, hmean⟩ | ⟨hT, h2, hmean⟩
    · exact hd hI hbounded hr (P i) (hP i) ⟨t, hAI (union_subset hGA hBA t.2)⟩
        ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) hwin.1 hwin.2
        (h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)))
        ((hmean i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
    · have hT : sSup I ∈ I := h1 ▸ hAI (hBA (τ t).2)
      have heq : (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ =
          (P i).conjugate.meanDistance ⟨sSup I, (hP i).fully hT⟩ :=
        congrArg _ (Subtype.ext h1)
      exact hstrip hr (P i) (hP i) hT ⟨t, hAI (union_subset hGA hBA t.2)⟩
        ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) (hτT t)
        (h2.trans (mul_le_mul_of_nonneg_right hδT₁ (sq_nonneg r)))
        (hS _ (heq ▸ hmean i))
        (by rw [← heq, sub_self]; positivity)
    · exact hstrip hr (P i) (hP i) hT ⟨t, hAI (union_subset hGA hBA t.2)⟩
        ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) (hτT t)
        (h2.trans (mul_le_mul_of_nonneg_right hδT₁ (sq_nonneg r)))
        (hS _ (hmean i).1) (hS _ (hmean i).2)

end Bamler.MetricFlowPair
