/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceSelectedExtension
import RicciFlow.Bamler.MetricFlow.CorrespondenceNearbyComparison
import RicciFlow.Bamler.MetricFlow.ComparisonEnlargeAmbientTime
import RicciFlow.Bamler.MetricFlow.ComparisonRetainGoodTimes
import RicciFlow.Bamler.MetricFlow.PairPastWindowModels
import RicciFlow.Bamler.MetricFlow.PairTerminalModels
/-! # Accuracy of one exact correspondence extension on good times

Journal Lemma7.9 (Inventiones 2023, pp. 1226-1228), depth-restricted form.
An exact extension `E` of an old correspondence `C` is given before every accuracy
parameter. Its cross costs are near-minimal at the good new times only. Every old
comparison of small radius then yields an actual comparison in that same `E` which
retains the good times and the old times. The exceptional set is exactly the
remaining ambient times; its measurability and volume are the hypotheses that
Definition5.5 requires of it.

The `ε/8` budget follows Agent G's audit consumer `one_extension_all_comparisons`
(the project notes),
which is recovered as the `G = A` corollary
`exists_exact_extension_with_comparisons_on_past_window`. The normalized past depth `L`
stays explicit; the unrestricted source claim of a depth-free threshold is not asserted.
-/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence
section Transfer
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B K : Set ℝ}

/-- Regard a comparison in a time restriction as a comparison in the same time
restriction of an intermediate time restriction. Couplings are unchanged. -/
def AdmissibleComparison.throughRestrict {E : Correspondence.{u, v} F A}
    (hBA : B ⊆ A) (hKA : K ⊆ A) (hBK : B ⊆ K) {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    (D : (E.restrictTime hBA).AdmissibleComparison i j μ ν J r) :
    ((E.restrictTime hKA).restrictTime hBK).AdmissibleComparison i j μ ν J r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined t ht := by
    have h := D.defined ht
    exact ⟨⟨⟨h.1.1, hBK h.1.2⟩, h.1.2⟩, ⟨⟨h.2.1, hBK h.2.2⟩, h.2.2⟩⟩
  coupling t := D.coupling t
  isCoupling t := D.isCoupling t
  volume_le := D.volume_le
  kernel_cost_le s t hst := D.kernel_cost_le s t hst

/-- Passing through an intermediate restriction keeps the exceptional set. -/
@[simp] theorem AdmissibleComparison.throughRestrict_exceptional
    {E : Correspondence.{u, v} F A} (hBA : B ⊆ A) (hKA : K ⊆ A) (hBK : B ⊆ K) {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    (D : (E.restrictTime hBA).AdmissibleComparison i j μ ν J r) :
    (D.throughRestrict hBA hKA hBK).exceptional = D.exceptional := rfl

/-- Passing through an intermediate restriction keeps every coupling. -/
@[simp] theorem AdmissibleComparison.throughRestrict_coupling
    {E : Correspondence.{u, v} F A} (hBA : B ⊆ A) (hKA : K ⊆ A) (hBK : B ⊆ K) {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
    (D : (E.restrictTime hBA).AdmissibleComparison i j μ ν J r)
    (t : (B \ D.exceptional : Set ℝ)) :
    (D.throughRestrict hBA hKA hBK).coupling t = D.coupling t := rfl

end Transfer
variable {I : Bool → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}

/-- Assembly on good times. An exact extension `E` of `C` has, at every good new
time, an actual isometry of the old ambient slice at the rounded time with small
canonical cross costs. Every old comparison retaining `B` then yields an actual
comparison in `E` retaining the good and old times. Its exceptional set is exactly
the remaining ambient times, and every coupling is the old coupling at the rounded
time pushed independently backward. -/
theorem AdmissibleComparison.exists_of_extension_on_good_times
    {G : Set ℝ} (C : Correspondence.{u, v} F B) (hC : C.IsFullyDefinedOn B)
    (E : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (hBA : B ⊆ A) (hGA : G ⊆ A) (hE : E.IsFullyDefinedOn (G ∪ B))
    (hold : E.restrictTime hBA = C)
    (τ : (G ∪ B : Set ℝ) → B) (hτ : Monotone τ) (hge : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ≤ τ t)
    (hfix : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∈ B → (τ t : ℝ) = t)
    (H : Bool → NNReal) (hH : ∀ i, (F i).IsHConcentrated (H i)) (a : Bool → ℝ≥0∞)
    (hnew : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
      ∃ e : C.Space (τ t) → E.Space ⟨t, union_subset hGA hBA t.2⟩, Isometry e ∧ ∀ i : Bool,
        (∫⁻ z, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2⟩ x)
          (e (C.embedding i ⟨τ t, hC i (τ t).2⟩ z))
          ∂(F i).kernel ⟨t, E.subset_domain i (hE i t.2)⟩
            ⟨τ t, C.subset_domain i (hC i (τ t).2)⟩ (hge t) z
          ∂((μ i).probability ⟨τ t, C.subset_domain i (hC i (τ t).2)⟩ : Measure _)) ≤ a i)
    {d : ℝ≥0∞} (htime : ∀ t : (G ∪ B : Set ℝ),
      ENNReal.ofReal ((H false : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((H true : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) ≤ d)
    {ρ R : ℝ} (D : C.AdmissibleComparison false true (μ false) (μ true) B ρ)
    (hR : 0 < R) (hsmall : a false + ENNReal.ofReal ρ + a true + d ≤ ENNReal.ofReal R)
    (hmeas : NullMeasurableSet (A \ (G ∪ B)) volume)
    (hvol : volume (A \ (G ∪ B)) ≤ ENNReal.ofReal (R ^ 2)) :
    ∃ D' : E.AdmissibleComparison false true (μ false) (μ true) (G ∪ B) R,
      D'.exceptional = A \ (G ∪ B) ∧
      ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
        ((F false).kernel ⟨t, E.subset_domain false (hE false t.2)⟩
          ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
        (F true).kernel ⟨t, E.subset_domain true (hE true t.2)⟩
          ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
          D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  subst hold
  have hKA : G ∪ B ⊆ A := union_subset hGA hBA
  have hBK : B ⊆ G ∪ B := subset_union_right
  let E' := E.restrictTime hKA
  have hE' : E'.IsFullyDefinedOn (G ∪ B) := fun i _ ht => ⟨hE i ht, ht⟩
  have hnew' : ∀ t : ((G ∪ B) \ B : Set ℝ),
      ∃ e : E'.Space ⟨τ ⟨t, t.2.1⟩, hBK (τ ⟨t, t.2.1⟩).2⟩ → E'.Space ⟨t, t.2.1⟩,
      Isometry e ∧ ∀ i : Bool,
      (∫⁻ z, ∫⁻ x, edist (E'.embedding i ⟨t, hE' i t.2.1⟩ x)
        (e (E'.embedding i ⟨τ ⟨t, t.2.1⟩, hE' i (hBK (τ ⟨t, t.2.1⟩).2)⟩ z))
        ∂(F i).kernel ⟨t, E'.subset_domain i (hE' i t.2.1)⟩
          ⟨τ ⟨t, t.2.1⟩, E'.subset_domain i (hE' i (hBK (τ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) z
        ∂((μ i).probability ⟨τ ⟨t, t.2.1⟩,
          E'.subset_domain i (hE' i (hBK (τ ⟨t, t.2.1⟩).2))⟩ : Measure _)) ≤ a i :=
    fun t => hnew ⟨t, t.2.1⟩ t.2.2
  obtain ⟨e, he, hcost⟩ := E'.exists_spatial_family_of_new_times hE' μ hBK τ hge hfix a hnew'
  obtain ⟨D₁, hex, hcoupling⟩ := (D.throughRestrict hBA hKA hBK).exists_of_time_rounding E'
    false true (μ false) (μ true) (fun _ ht => ⟨hE' false ht, hE' true ht⟩) hBK τ hτ hge
    (hH false) (hH true) e he (fun s => hcost s false) (fun s => hcost s true) htime hR hsmall
  refine ⟨D₁.enlargeAmbientTime hKA hmeas le_rfl (by rw [hex, measure_empty, add_zero]; exact hvol),
    ?_, fun t => hcoupling t⟩
  change (A \ (G ∪ B)) ∪ D₁.exceptional = A \ (G ∪ B)
  rw [hex, union_empty]

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- The square-root time terms of the backward push are at most `ε r / 8` once the
time gap is at most `δ r²`. (Adapted from `time_term_le` in Agent G's audit consumer
`ConsumerOneExtensionComparisons.lean`.) -/
private theorem sqrt_time_term_le {H : NNReal} {x δ ε r : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ δ * r ^ 2) (hδ : δ ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1)) (hε : 0 < ε) (hr : 0 < r) :
    ENNReal.ofReal ((H : ℝ) * x) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal ((ε / 8) * r) := by
  have hH : (0 : ℝ) ≤ H := H.2
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hH hx0) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.sqrt_eq_rpow, show (ε / 8) * r = Real.sqrt (((ε / 8) * r) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  have h3 : (H : ℝ) * ((ε / 8) ^ 2 / ((H : ℝ) + 1)) ≤ (ε / 8) ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ε / 8)]
  calc (H : ℝ) * x ≤ H * (δ * r ^ 2) := mul_le_mul_of_nonneg_left hx hH
    _ ≤ H * ((ε / 8) ^ 2 / ((H : ℝ) + 1) * r ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ (sq_nonneg r)) hH
    _ = (H * ((ε / 8) ^ 2 / ((H : ℝ) + 1))) * r ^ 2 := by ring
    _ ≤ (ε / 8) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
    _ = ((ε / 8) * r) ^ 2 := by ring

/-- Two eighths of `ε r` make a quarter of `ε r`. -/
private theorem ofReal_eighth_add_eighth {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ENNReal.ofReal ((ε / 8) * r) + ENNReal.ofReal ((ε / 8) * r) =
      ENNReal.ofReal ((ε / 4) * r) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The common pair-level step, for any explicit budget `δ`. Let `E` be an exact
extension of `C` with near-minimal cross costs at the good new times `G \ B`. If every
good new time has, for both pairs, an actual nearby spatial model to its rounded time of
canonical cost at most `ε r / 8`, rounds forward by at most `δ r²`, and
`δ ≤ min ((ε/8)², (ε/8)²/(H+1), ε/4)`, then every old comparison of radius at most `δ r`
retaining `B` yields an actual comparison in `E` of radius `ε r` retaining `G ∪ B`,
with exceptional set exactly `A \ (G ∪ B)` and the old rounded couplings pushed
independently backward. The threshold theorems below supply the models. -/
theorem exists_extension_comparison_of_new_time_models
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r ε δ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ₂ : δ ≤ (ε / 8) ^ 2) (hδ₃ : δ ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1))
    (hδ₄ : δ ≤ ε / 4)
    (P : Bool → MetricFlowPair.{u} I) (hP : ∀ i, (P i).CompactnessBounds I H V b r)
    {A B G : Set ℝ} (hAI : A ⊆ I) (hBA : B ⊆ A) (hGA : G ⊆ A)
    (C : Correspondence.{u, v} (fun i => (P i).flow) B) (hC : C.IsFullyDefinedOn B)
    (E : Correspondence.{u, v} (fun i => (P i).flow) A) (hE : E.IsFullyDefinedOn (G ∪ B))
    (hold : E.restrictTime hBA = C)
    (τ : (G ∪ B : Set ℝ) → B) (hτ : Monotone τ) (hge : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ≤ τ t)
    (hfix : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∈ B → (τ t : ℝ) = t)
    (hnear : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
      ∃ e : C.Space (τ t) → E.Space ⟨t, union_subset hGA hBA t.2⟩, Isometry e ∧ ∀ i : Bool,
        ∀ f : Metric.CommonEmbedding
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
            Measure _)) + ENNReal.ofReal (Real.sqrt ((τ t : ℝ) - t)))
    (htime : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → (τ t : ℝ) - t ≤ δ * r ^ 2)
    (hmodel : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → ∀ i : Bool,
      ∃ f : Metric.CommonEmbedding
          ((P i).flow.Slice ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩)
          ((P i).flow.Slice ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩),
        (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
          ∂(P i).flow.kernel ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩
            ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ (hge t) y
          ∂((P i).conjugate.probability ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ :
            Measure _)) ≤ ENNReal.ofReal ((ε / 8) * r))
    (hmeas : NullMeasurableSet (A \ (G ∪ B)) volume)
    (hvol : volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2))
    {ρ : ℝ} (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ)
    (hρ : ρ ≤ δ * r) :
    ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
        (G ∪ B) (ε * r),
      D'.exceptional = A \ (G ∪ B) ∧
      ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
        ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
          ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
        (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
          ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
          D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  have hnew : ∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
      ∃ e : C.Space (τ t) → E.Space ⟨t, union_subset hGA hBA t.2⟩, Isometry e ∧ ∀ i : Bool,
        (∫⁻ z, ∫⁻ x, edist (E.embedding i ⟨t, hE i t.2⟩ x)
          (e (C.embedding i ⟨τ t, hC i (τ t).2⟩ z))
          ∂(P i).flow.kernel ⟨t, E.subset_domain i (hE i t.2)⟩
            ⟨τ t, C.subset_domain i (hC i (τ t).2)⟩ (hge t) z
          ∂((P i).conjugate.probability ⟨τ t, C.subset_domain i (hC i (τ t).2)⟩ :
            Measure _)) ≤ ENNReal.ofReal ((ε / 4) * r) := by
    intro t ht
    obtain ⟨e, he, hcost⟩ := hnear t ht
    refine ⟨e, he, fun i => ?_⟩
    obtain ⟨f, hf⟩ := hmodel t ht i
    have hsqrt : Real.sqrt ((τ t : ℝ) - t) ≤ (ε / 8) * r := by
      rw [show (ε / 8) * r = Real.sqrt (((ε / 8) * r) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have h1 := htime t ht
      have h2 := mul_le_mul_of_nonneg_right hδ₂ (sq_nonneg r)
      nlinarith
    calc _ ≤ _ := hcost i f
      _ ≤ ENNReal.ofReal ((ε / 8) * r) + ENNReal.ofReal ((ε / 8) * r) :=
        add_le_add hf (ENNReal.ofReal_le_ofReal hsqrt)
      _ = _ := ofReal_eighth_add_eighth hε hr
  have htime' : ∀ t : (G ∪ B : Set ℝ), (τ t : ℝ) - t ≤ δ * r ^ 2 := by
    intro t
    by_cases ht : (t : ℝ) ∈ B
    · rw [hfix t ht, sub_self]
      positivity
    · exact htime t ht
  have hbudget : ∀ t : (G ∪ B : Set ℝ),
      ENNReal.ofReal ((H : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal ((H : ℝ) * ((τ t : ℝ) - t)) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal ((ε / 4) * r) := by
    intro t
    have h := sqrt_time_term_le (H := H) (sub_nonneg.mpr (hge t)) (htime' t) hδ₃ hε hr
    exact (add_le_add h h).trans_eq (ofReal_eighth_add_eighth hε hr)
  have hsmall : ENNReal.ofReal ((ε / 4) * r) + ENNReal.ofReal ρ +
      ENNReal.ofReal ((ε / 4) * r) + ENNReal.ofReal ((ε / 4) * r) ≤
        ENNReal.ofReal (ε * r) := by
    have hρ' : ρ ≤ (ε / 4) * r := hρ.trans (mul_le_mul_of_nonneg_right hδ₄ hr.le)
    calc _ ≤ ENNReal.ofReal ((ε / 4) * r) + ENNReal.ofReal ((ε / 4) * r) +
          ENNReal.ofReal ((ε / 4) * r) + ENNReal.ofReal ((ε / 4) * r) := by
          gcongr
      _ = ENNReal.ofReal (ε * r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  exact D.exists_of_extension_on_good_times C hC E (fun i => (P i).conjugate) hBA hGA hE hold
    τ hτ hge hfix (fun _ => H) (fun i => (hP i).concentrated)
    (fun _ => ENNReal.ofReal ((ε / 4) * r)) hnew hbudget (by positivity) hsmall hmeas hvol

/-- Journal Lemma7.9 on a prescribed past window, in hypothesis form, with the
normalized depth `L` explicit. One threshold `δ`, depending only on `H, V, L, gap, ε`,
is chosen before all intervals, scales, profiles, pairs, correspondences, extensions,
good sets, rounding maps and comparisons. Let `E` be ANY exact extension of `C` whose
actual ambient isometries have near-minimal cross costs at the good new times `G \ B`.
If those times round forward by at most `δ r²` into the past window, with mean
increments at most `δ r`, then every old comparison of radius at most `δ r` retaining
`B` yields an actual comparison in that same `E` of radius `ε r` retaining `G ∪ B`.
Its exceptional set is exactly `A \ (G ∪ B)`, whose measurability and volume bound
`(ε r)²` are assumed, as Definition5.5 requires. Every coupling is the old coupling
at the rounded time pushed independently backward. The unrestricted source claim, with
`δ` independent of the depth, is NOT asserted. -/
theorem exists_threshold_for_extension_comparisons_on_past_window
    (H V L : NNReal) {gap ε : ℝ} (hgap : 0 < gap) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        {b : ℝ → ℝ} (P : Bool → MetricFlowPair.{u} I)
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
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → (τ t : ℝ) - t ≤ δ * r ^ 2) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
          sSup I - (L : ℝ) * r ^ 2 ≤ τ t ∧ (τ t : ℝ) ≤ sSup I - gap * r ^ 2) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → ∀ i : Bool,
          (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
            (P i).conjugate.meanDistance
              ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δ * r) →
        NullMeasurableSet (A \ (G ∪ B)) volume →
        volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δ * r →
          ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = A \ (G ∪ B) ∧
            ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
              ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
                ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
              (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
                ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
                D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  obtain ⟨δ₀, hδ₀, hd⟩ :=
    exists_nearby_models_on_past_window.{u} H V L hgap (show 0 < ε / 8 by positivity)
  let δ := min (min δ₀ ((ε / 8) ^ 2)) (min ((ε / 8) ^ 2 / ((H : ℝ) + 1)) (ε / 4))
  have hδ₁ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (ε / 8) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ :=
    lt_min (lt_min hδ₀ (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro I hI hbounded r hr b P hP A B G hAI hBA hGA C hC E hE hold τ hτ hge hfix hnear htime
    hwin hmean hmeas hvol ρ D hρ
  refine exists_extension_comparison_of_new_time_models hr hε hδ hδ₂ hδ₃ hδ₄ P hP hAI hBA hGA
    C hC E hE hold τ hτ hge hfix hnear htime ?_ hmeas hvol D hρ
  intro t ht i
  exact hd hI hbounded hr (P i) (hP i) ⟨t, hAI (union_subset hGA hBA t.2)⟩
    ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) (hwin t ht).1 (hwin t ht).2
    ((htime t ht).trans (mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg r)))
    ((hmean t ht i).trans (mul_le_mul_of_nonneg_right hδ₁ hr.le))

/-- A terminal nearby model, transported to any time equal to the terminal time. -/
private theorem exists_model_of_eq_terminal {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ}
    {r δ a : ℝ} (P : MetricFlowPair.{u} I) (hP : P.CompactnessBounds I H V b r)
    (hterm : ∀ (hT : sSup I ∈ I) (s : I) (hs : (s : ℝ) ≤ sSup I),
      sSup I - (s : ℝ) ≤ δ * r ^ 2 →
      P.conjugate.meanDistance ⟨sSup I, hP.fully hT⟩ -
        P.conjugate.meanDistance ⟨s, hP.fully s.2⟩ ≤ δ * r →
      ∃ e : Metric.CommonEmbedding (P.flow.Slice ⟨s, hP.fully s.2⟩)
          (P.flow.Slice ⟨sSup I, hP.fully hT⟩),
        (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
          ∂P.flow.kernel ⟨s, hP.fully s.2⟩ ⟨sSup I, hP.fully hT⟩ hs y
          ∂(P.conjugate.probability ⟨sSup I, hP.fully hT⟩ :
            Measure (P.flow.Slice ⟨sSup I, hP.fully hT⟩))) ≤ ENNReal.ofReal a)
    (s q : I) (hsq : s ≤ q) (hq : (q : ℝ) = sSup I) (htime : (q : ℝ) - s ≤ δ * r ^ 2)
    (hmean : P.conjugate.meanDistance ⟨q, hP.fully q.2⟩ -
      P.conjugate.meanDistance ⟨s, hP.fully s.2⟩ ≤ δ * r) :
    ∃ e : Metric.CommonEmbedding (P.flow.Slice ⟨s, hP.fully s.2⟩)
        (P.flow.Slice ⟨q, hP.fully q.2⟩),
      (∫⁻ y, ∫⁻ x, edist (e.left x) (e.right y)
        ∂P.flow.kernel ⟨s, hP.fully s.2⟩ ⟨q, hP.fully q.2⟩ hsq y
        ∂(P.conjugate.probability ⟨q, hP.fully q.2⟩ :
          Measure (P.flow.Slice ⟨q, hP.fully q.2⟩))) ≤ ENNReal.ofReal a := by
  obtain ⟨q, hqI⟩ := q
  change q = sSup I at hq
  subst hq
  exact hterm hqI s hsq htime hmean

/-- Journal Lemma7.9 at a retained terminal time, in hypothesis form. Every good new
time rounds forward to the terminal time `sSup I`, so no past-depth parameter occurs.
One threshold `δ`, depending only on `H, V`, the terminal mass profile `b` and `ε`, is
chosen before all intervals, scales, pairs, correspondences, extensions, good sets,
rounding maps and comparisons. The conclusion is that of
`exists_threshold_for_extension_comparisons_on_past_window`. -/
theorem exists_threshold_for_extension_comparisons_at_terminal
    (H V : NNReal) (b : ℝ → ℝ) (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} {r : ℝ} (_hr : 0 < r) (P : Bool → MetricFlowPair.{u} I)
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
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → (τ t : ℝ) - t ≤ δ * r ^ 2) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → (τ t : ℝ) = sSup I) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → ∀ i : Bool,
          (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
            (P i).conjugate.meanDistance
              ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δ * r) →
        NullMeasurableSet (A \ (G ∪ B)) volume →
        volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δ * r →
          ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = A \ (G ∪ B) ∧
            ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
              ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
                ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
              (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
                ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
                D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  obtain ⟨δT, hδT, hterm⟩ :=
    exists_nearby_models_at_terminal.{u} H V b hb (show 0 < ε / 8 by positivity)
  let δ := min (min δT ((ε / 8) ^ 2)) (min ((ε / 8) ^ 2 / ((H : ℝ) + 1)) (ε / 4))
  have hδ₁ : δ ≤ δT := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (ε / 8) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ :=
    lt_min (lt_min hδT (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro I r hr P hP A B G hAI hBA hGA C hC E hE hold τ hτ hge hfix hnear htime hT hmean hmeas
    hvol ρ D hρ
  refine exists_extension_comparison_of_new_time_models hr hε hδ hδ₂ hδ₃ hδ₄ P hP hAI hBA hGA
    C hC E hE hold τ hτ hge hfix hnear htime ?_ hmeas hvol D hρ
  intro t ht i
  exact exists_model_of_eq_terminal (P i) (hP i)
    (fun hT' s hs => hterm hr (P i) (hP i) hT' s hs) ⟨t, hAI (union_subset hGA hBA t.2)⟩
    ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) (hT t ht)
    ((htime t ht).trans (mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg r)))
    ((hmean t ht i).trans (mul_le_mul_of_nonneg_right hδ₁ hr.le))

/-- Journal Lemma7.9 with mixed rounding, in hypothesis form: every good new time
rounds forward either into the prescribed past window or to the terminal time
`sSup I`. One threshold `δ`, depending only on `H, V, L, gap`, the terminal mass
profile `b` and `ε`, is chosen before all intervals, scales, pairs, correspondences,
extensions, good sets, rounding maps and comparisons. The conclusion is that of
`exists_threshold_for_extension_comparisons_on_past_window`. -/
theorem exists_threshold_for_extension_comparisons_on_past_window_or_terminal
    (H V L : NNReal) (b : ℝ → ℝ) (hb : ∀ a ∈ Ioo (0 : ℝ) 1, 0 < b a) {gap ε : ℝ}
    (hgap : 0 < gap) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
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
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → (τ t : ℝ) - t ≤ δ * r ^ 2) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B →
          (sSup I - (L : ℝ) * r ^ 2 ≤ τ t ∧ (τ t : ℝ) ≤ sSup I - gap * r ^ 2) ∨
            (τ t : ℝ) = sSup I) →
        (∀ t : (G ∪ B : Set ℝ), (t : ℝ) ∉ B → ∀ i : Bool,
          (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
            (P i).conjugate.meanDistance
              ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δ * r) →
        NullMeasurableSet (A \ (G ∪ B)) volume →
        volume (A \ (G ∪ B)) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∀ {ρ : ℝ}
          (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate B ρ),
          ρ ≤ δ * r →
          ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              (G ∪ B) (ε * r),
            D'.exceptional = A \ (G ∪ B) ∧
            ∀ t : (G ∪ B : Set ℝ), D'.coupling ⟨t, D'.retained t.2⟩ =
              ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
                ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
              (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
                ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
                D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  obtain ⟨δ₀, hδ₀, hd⟩ :=
    exists_nearby_models_on_past_window.{u} H V L hgap (show 0 < ε / 8 by positivity)
  obtain ⟨δT, hδT, hterm⟩ :=
    exists_nearby_models_at_terminal.{u} H V b hb (show 0 < ε / 8 by positivity)
  let δ := min (min (min δ₀ δT) ((ε / 8) ^ 2)) (min ((ε / 8) ^ 2 / ((H : ℝ) + 1)) (ε / 4))
  have hδ₀' : δ ≤ δ₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδT' : δ ≤ δT := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₂ : δ ≤ (ε / 8) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ₀ hδT) (by positivity))
    (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro I hI hbounded r hr P hP A B G hAI hBA hGA C hC E hE hold τ hτ hge hfix hnear htime hcase
    hmean hmeas hvol ρ D hρ
  refine exists_extension_comparison_of_new_time_models hr hε hδ hδ₂ hδ₃ hδ₄ P hP hAI hBA hGA
    C hC E hE hold τ hτ hge hfix hnear htime ?_ hmeas hvol D hρ
  intro t ht i
  rcases hcase t ht with hwin | hT
  · exact hd hI hbounded hr (P i) (hP i) ⟨t, hAI (union_subset hGA hBA t.2)⟩
      ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) hwin.1 hwin.2
      ((htime t ht).trans (mul_le_mul_of_nonneg_right hδ₀' (sq_nonneg r)))
      ((hmean t ht i).trans (mul_le_mul_of_nonneg_right hδ₀' hr.le))
  · exact exists_model_of_eq_terminal (P i) (hP i)
      (fun hT' s hs => hterm hr (P i) (hP i) hT' s hs) ⟨t, hAI (union_subset hGA hBA t.2)⟩
      ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) hT
      ((htime t ht).trans (mul_le_mul_of_nonneg_right hδT' (sq_nonneg r)))
      ((hmean t ht i).trans (mul_le_mul_of_nonneg_right hδT' hr.le))

/-- Journal Lemma7.9 with mixed rounding in the TOP-SPLIT order of
`exists_eventual_finite_nearby_models`. A terminal threshold `δT`, depending only on
`H, V`, the terminal mass profile `b` and `ε`, is chosen first; then for every depth `L`
and gap `gap` a window threshold `δ ≤ δT`. Every good new time rounds forward either
into the past window (gap `δ r²`, mean increments `δ r`) or exactly to the terminal time
`sSup I` (gap `δT r²`, mean increments `δT r`). Every old comparison of radius at most
`δT r` retaining `B` then yields the conclusion of
`exists_threshold_for_extension_comparisons_on_past_window`. Good new times may thus lie
in the whole terminal strip of width `δT r²`, not only below `sSup I - δ r²`. -/
theorem exists_threshold_for_extension_comparisons_on_past_window_or_terminal_split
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
                  ⟨t, (hP i).fully (hAI (union_subset hGA hBA t.2))⟩ ≤ δT * r)) →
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
  obtain ⟨δT₀, hδT₀, hterm⟩ :=
    exists_nearby_models_at_terminal.{u} H V b hb (show 0 < ε / 8 by positivity)
  let δT := min (min δT₀ ((ε / 8) ^ 2)) (min ((ε / 8) ^ 2 / ((H : ℝ) + 1)) (ε / 4))
  have hδT₁ : δT ≤ δT₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δT ≤ (ε / 8) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δT ≤ (ε / 8) ^ 2 / ((H : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δT ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδT : 0 < δT :=
    lt_min (lt_min hδT₀ (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨δT, hδT, fun L gap hgap => ?_⟩
  obtain ⟨δ₀, hδ₀, hd⟩ :=
    exists_nearby_models_on_past_window.{u} H V L hgap (show 0 < ε / 8 by positivity)
  refine ⟨min δ₀ δT, lt_min hδ₀ hδT, min_le_right _ _, ?_⟩
  intro I hI hbounded r hr P hP A B G hAI hBA hGA C hC E hE hold τ hτ hge hfix hnear hcase
    hmeas hvol ρ D hρ
  refine exists_extension_comparison_of_new_time_models hr hε hδT hδ₂ hδ₃ hδ₄ P hP hAI hBA
    hGA C hC E hE hold τ hτ hge hfix hnear ?_ ?_ hmeas hvol D hρ
  · intro t ht
    rcases hcase t ht with ⟨h1, -, -⟩ | ⟨h1, h2, -⟩
    · exact h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r))
    · rw [h1]; exact h2
  · intro t ht i
    rcases hcase t ht with ⟨h1, hwin, hmean⟩ | ⟨h1, h2, hmean⟩
    · exact hd hI hbounded hr (P i) (hP i) ⟨t, hAI (union_subset hGA hBA t.2)⟩
        ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) hwin.1 hwin.2
        (h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg r)))
        ((hmean i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
    · refine exists_model_of_eq_terminal (P i) (hP i)
        (fun hT' s hs => hterm hr (P i) (hP i) hT' s hs) ⟨t, hAI (union_subset hGA hBA t.2)⟩
        ⟨τ t, hAI (hBA (τ t).2)⟩ (hge t) h1 ?_
        ((hmean i).trans (mul_le_mul_of_nonneg_right hδT₁ hr.le))
      change (τ t : ℝ) - t ≤ δT₀ * r ^ 2
      rw [h1]
      exact h2.trans (mul_le_mul_of_nonneg_right hδT₁ (sq_nonneg r))

/-- The depth-restricted core of journal Lemma7.9 over the whole new time set. ONE
exact extension `E` of the original correspondence, with near-minimal cross costs, is
chosen before every accuracy parameter. Then for every `ε` there is `δ` such that every
old comparison of radius at most `δ r` retaining
`B` yields, under forward rounding by at most `δ r²` into the past window with mean
increments at most `δ r`, an actual comparison in that same `E` over all of `A` with
radius `ε r`, no exceptional time, and every coupling the old rounded coupling pushed
independently backward. This is the good-set theorem with `G = A`. In this type `δ` is
chosen after the data; the proof takes it from
`exists_threshold_for_extension_comparisons_on_past_window`, which is where the
dependence on `H, V, L, gap, ε` alone is stated. -/
theorem exists_exact_extension_with_comparisons_on_past_window
    (H V L : NNReal) {gap : ℝ} (hgap : 0 < gap)
    {I : Set ℝ} (hI : OrdConnected I) (hbounded : BddAbove I) {r : ℝ} (hr : 0 < r)
    {b : ℝ → ℝ} (P : Bool → MetricFlowPair.{u} I)
    (hP : ∀ i, (P i).CompactnessBounds I H V b r)
    {A B : Set ℝ} (hAI : A ⊆ I) (hBA : B ⊆ A)
    (C : Correspondence.{u, v} (fun i => (P i).flow) B) (hC : C.IsFullyDefinedOn B)
    (τ : A → B) (hτ : Monotone τ) (hge : ∀ t : A, (t : ℝ) ≤ τ t)
    (hfix : ∀ t : A, (t : ℝ) ∈ B → (τ t : ℝ) = t) :
    ∃ E : Correspondence.{u, v} (fun i => (P i).flow) A, ∃ hE : E.IsFullyDefinedOn A,
      E.restrictTime hBA = C ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ {ρ : ℝ} (D : C.AdmissibleComparison false true (P false).conjugate
            (P true).conjugate B ρ),
          ρ ≤ δ * r →
          (∀ t : A, (t : ℝ) ∉ B → (τ t : ℝ) - t ≤ δ * r ^ 2) →
          (∀ t : A, (t : ℝ) ∉ B →
            sSup I - (L : ℝ) * r ^ 2 ≤ τ t ∧ (τ t : ℝ) ≤ sSup I - gap * r ^ 2) →
          (∀ t : A, (t : ℝ) ∉ B → ∀ i : Bool,
            (P i).conjugate.meanDistance ⟨τ t, (hP i).fully (hAI (hBA (τ t).2))⟩ -
              (P i).conjugate.meanDistance ⟨t, (hP i).fully (hAI t.2)⟩ ≤ δ * r) →
          ∃ D' : E.AdmissibleComparison false true (P false).conjugate (P true).conjugate
              A (ε * r),
            D'.exceptional = ∅ ∧
            ∀ t : A, D'.coupling ⟨t, D'.retained t.2⟩ =
              ((P false).flow.kernel ⟨t, E.subset_domain false (hE false t.2)⟩
                ⟨τ t, C.subset_domain false (hC false (τ t).2)⟩ (hge t) ∥ₖ
              (P true).flow.kernel ⟨t, E.subset_domain true (hE true t.2)⟩
                ⟨τ t, C.subset_domain true (hC true (τ t).2)⟩ (hge t)) ∘ₘ
                D.coupling ⟨τ t, D.retained (τ t).2⟩ := by
  let τ' : (A \ B : Set ℝ) → B := fun t => τ ⟨t, t.2.1⟩
  have hτ' : ∀ t : (A \ B : Set ℝ), (t : ℝ) < τ' t := fun t =>
    lt_of_le_of_ne (hge ⟨t, t.2.1⟩) fun h => t.2.2 (h ▸ (τ ⟨t, t.2.1⟩).2)
  obtain ⟨E, hE, hold, hm⟩ := C.exists_exact_near_minimal_extension
    (fun i => (P i).conjugate) hBA (fun i => hAI.trans (hP i).fully) hC τ' hτ'
  refine ⟨E, hE, hold, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_threshold_for_extension_comparisons_on_past_window.{u, v} H V L hgap hε
  refine ⟨δ, hδ, ?_⟩
  intro ρ D hρ htime hwin hmean
  have hAB : A ∪ B ⊆ A := union_subset subset_rfl hBA
  have hempty : A \ (A ∪ B) = ∅ := sdiff_eq_empty.mpr subset_union_left
  obtain ⟨D', hex, hcoup⟩ := hacc hI hbounded hr P hP hAI hBA subset_rfl C hC E (hE.mono hAB)
    hold (fun t => τ ⟨t, hAB t.2⟩) (fun _ _ hst => hτ hst) (fun t => hge ⟨t, hAB t.2⟩)
    (fun t ht => hfix ⟨t, hAB t.2⟩ ht) (fun t ht => hm ⟨t, hAB t.2, ht⟩)
    (fun t ht => htime ⟨t, hAB t.2⟩ ht) (fun t ht => hwin ⟨t, hAB t.2⟩ ht)
    (fun t ht i => hmean ⟨t, hAB t.2⟩ ht i)
    (by rw [hempty]; exact nullMeasurableSet_empty)
    (by rw [hempty, measure_empty]; exact zero_le) D hρ
  have hret : A ⊆ A \ D'.exceptional := by
    rw [hex, hempty, sdiff_empty]
  exact ⟨D'.retainGoodTimes hret, hex.trans hempty, fun t => hcoup ⟨t, subset_union_left t.2⟩⟩

end Bamler.MetricFlowPair
