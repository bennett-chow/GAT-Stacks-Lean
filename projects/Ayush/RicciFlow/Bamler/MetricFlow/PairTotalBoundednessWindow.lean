/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceTimewiseStep
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientTime
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
import RicciFlow.Bamler.MetricFlow.PairFiniteCompactness
import RicciFlow.Bamler.MetricFlow.PairFamilyComparison
/-! # Corrected journal Lemma 7.11 with an explicit past depth

Printed Lemma 7.11 (`Lem_tot_bounded_I0I1`, arXiv v2 l.4496-4512) claims one threshold
`δ(ε, H, V, b)`. Let `I₀ ⊆ I₁ ⊆ I` with `I₀` finite and `|I \ I₁| ≤ (ε r)²`, and suppose
every `t ∈ I₁` has a least `t' ∈ I₀ ∩ [t, t + δ r²]` with mean-distance increments at
most `δ r`. Then a subsequence of fully defined pairs in `F^I_I(H, V, b, r)` is pairwise
`ε r`-close in `d_F^{I₁}`.

That depth-free claim is refuted on paper, with Lean-checked elementary cores (S-9,
independently verified by V-9): see
the project notes and
the project notes. In the
counterexample the only window crossing a jump of the slice geometry has a deep rounded
time, where the mean-distance increment is small but the slices stay far apart.

This file proves weaker, depth-explicit statements. In
`exists_threshold_subseq_pairwise_fDistance_le_on_past_window` each new time
`t ∈ I₁ \ I₀` must round into the past window `[sup I - L r², sup I - gap r²]`, and the
threshold depends on `(H, V, L, gap, ε)`. The variant
`exists_threshold_subseq_pairwise_fDistance_le_on_past_window_or_top_strip` adds terminal
and top-strip branches in the top-split order; its terminal branch is a special case of the
strip branch, kept for convenience. The proofs compose existing pieces:
* journal Lemma 7.10 on `I₀`;
* one exact near-minimal extension per pair, along the least forward rounding into `I₀`;
* the depth-restricted Lemma 7.9 step on the whole interval,
  `exists_threshold_for_ambient_comparisons_on_past_window`, and for the variant its
  terminal-strip form `exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip`.

The first two pieces and the exit to the intrinsic distance are shared, in the private
theorem `exists_subseq_pairwise_fDistance_le_of_step`; each public theorem supplies its step.
-/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
universe u
namespace Bamler.MetricFlowPair

/-- The common part of the two corrected forms of journal Lemma 7.11.

Let `σ : I₁ → I₀` round every time of `I₁` to the least time of `I₀` in `[t, t + w r²]`. Journal
Lemma 7.10 on `I₀` gives a subsequence whose old comparisons on `I₀` eventually have radius below
`w r`. For each pair of its members one exact extension to `I₁`, near-minimal along `σ`, and one
extension of it to `I` are built. The accuracy step is the hypothesis `hstep`. Take any two
members `P (g false)`, `P (g true)`, any correspondence `C` of them fully defined on `I₀`, any
such extensions `E` to `I₁` and `Ehat` to `I`, and any comparison in `C` of radius at most `w r`
retaining `I₀`. Then `hstep` must give a comparison in `Ehat` of radius `ε r` retaining `I₁`. It
receives the monotonicity, the forward bound and the fixed points of `σ`. Under `hstep` a strictly
increasing subsequence is pairwise within `ε r` in the intrinsic distance retaining `I₁`. -/
private theorem exists_subseq_pairwise_fDistance_le_of_step {H V : NNReal} {b : ℝ → ℝ}
    {I : Set ℝ} (hI : OrdConnected I) (hbounded : BddAbove I) {r : ℝ} (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
    {I₀ I₁ : Set ℝ} (hfin : I₀.Finite) (h01 : I₀ ⊆ I₁) (h1 : I₁ ⊆ I) {w ε : ℝ} (hw : 0 < w)
    (σ : I₁ → I₀) (hσ : ∀ t : I₁, IsLeast (I₀ ∩ Icc (t : ℝ) (t + w * r ^ 2)) (σ t))
    (hstep : ∀ (g : Bool → ℕ)
      (C : MetricFlow.Correspondence.{u, u} (fun c => (P (g c)).flow) I₀)
      (hC : C.IsFullyDefinedOn I₀)
      (E : MetricFlow.Correspondence.{u, u} (fun c => (P (g c)).flow) I₁)
      (hE : E.IsFullyDefinedOn I₁) (_hold : E.restrictTime h01 = C)
      (Ehat : MetricFlow.Correspondence.{u, u} (fun c => (P (g c)).flow) I)
      (_hEhat : Ehat.restrictTime h1 = E),
      Monotone σ → ∀ hge : ∀ t : I₁, (t : ℝ) ≤ σ t, (∀ t : I₁, (t : ℝ) ∈ I₀ → (σ t : ℝ) = t) →
      (∀ t : (I₁ \ I₀ : Set ℝ), ∃ e : C.Space (σ ⟨t, t.2.1⟩) → E.Space ⟨t, t.2.1⟩,
        Isometry e ∧ ∀ c : Bool, ∀ f : Metric.CommonEmbedding
            ((P (g c)).flow.Slice ⟨t, (hP (g c)).fully (h1 t.2.1)⟩)
            ((P (g c)).flow.Slice ⟨σ ⟨t, t.2.1⟩, (hP (g c)).fully (h1 (h01 (σ ⟨t, t.2.1⟩).2))⟩),
          (∫⁻ y, ∫⁻ x, edist (E.embedding c ⟨t, hE c t.2.1⟩ x)
            (e (C.embedding c ⟨σ ⟨t, t.2.1⟩, hC c (σ ⟨t, t.2.1⟩).2⟩ y))
            ∂(P (g c)).flow.kernel ⟨t, (hP (g c)).fully (h1 t.2.1)⟩
              ⟨σ ⟨t, t.2.1⟩, (hP (g c)).fully (h1 (h01 (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
            ∂((P (g c)).conjugate.probability
              ⟨σ ⟨t, t.2.1⟩, (hP (g c)).fully (h1 (h01 (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) ≤
          (∫⁻ y, ∫⁻ x, edist (f.left x) (f.right y)
            ∂(P (g c)).flow.kernel ⟨t, (hP (g c)).fully (h1 t.2.1)⟩
              ⟨σ ⟨t, t.2.1⟩, (hP (g c)).fully (h1 (h01 (σ ⟨t, t.2.1⟩).2))⟩ (hge ⟨t, t.2.1⟩) y
            ∂((P (g c)).conjugate.probability
              ⟨σ ⟨t, t.2.1⟩, (hP (g c)).fully (h1 (h01 (σ ⟨t, t.2.1⟩).2))⟩ : Measure _)) +
            ENNReal.ofReal (Real.sqrt ((σ ⟨t, t.2.1⟩ : ℝ) - t))) →
      ∀ {ρ : ℝ} (_D : C.AdmissibleComparison false true (P (g false)).conjugate
        (P (g true)).conjugate I₀ ρ), ρ ≤ w * r →
        Nonempty (Ehat.AdmissibleComparison false true (P (g false)).conjugate
          (P (g true)).conjugate I₁ (ε * r))) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∀ i j, (P (κ i)).fDistance (P (κ j)) I₁ ≤ ENNReal.ofReal (ε * r) := by
  have : Finite I₀ := hfin.to_subtype
  obtain ⟨κ, hκ, C, -, -, htimes, hcauchy⟩ :=
    exists_finite_correspondence_cauchy_of_compactnessBounds hI hbounded (h01.trans h1) P hr
      hb hP
  have hwr : 0 < w * r := mul_pos hw hr
  obtain ⟨N, hN⟩ := hcauchy (w * r / 2) (by positivity)
  -- The least forward rounding is monotone, lies at or after each time and fixes `I₀`.
  have hge : ∀ t : I₁, (t : ℝ) ≤ σ t := fun t => (hσ t).1.2.1
  have hσmono : Monotone σ := by
    intro s t hst
    change (σ s : ℝ) ≤ σ t
    by_cases h : (σ t : ℝ) ≤ (s : ℝ) + w * r ^ 2
    · exact (hσ s).2 ⟨(σ t).2, (show (s : ℝ) ≤ t from hst).trans (hge t), h⟩
    · exact (hσ s).1.2.2.trans (not_le.mp h).le
  have hfix : ∀ t : I₁, (t : ℝ) ∈ I₀ → (σ t : ℝ) = t := fun t ht =>
    le_antisymm ((hσ t).2 ⟨ht, le_rfl, le_add_of_nonneg_right (by positivity)⟩) (hge t)
  refine ⟨fun n => κ (n + N), fun a c hac => hκ (Nat.add_lt_add_right hac N), ?_⟩
  intro i j
  -- The two selected pairs, as a Bool-indexed family.
  let g : Bool → ℕ := fun c => cond c (j + N) (i + N)
  let C' : MetricFlow.Correspondence.{u, u} (fun c => (P (κ (g c))).flow) I₀ := C.reindex g
  have hC' : C'.IsFullyDefinedOn I₀ := fun c => (htimes (g c)).symm.subset
  -- An old comparison on `I₀` of radius below `w r`, from the Cauchy tail.
  have hlt : C.fDistanceWithin (i + N) (j + N) (P (κ (i + N))).conjugate
      (P (κ (j + N))).conjugate I₀ < ENNReal.ofReal (w * r) :=
    (hN (i + N) (Nat.le_add_left N i) (j + N) (Nat.le_add_left N j)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hwr).mpr (by linarith))
  obtain ⟨ρ, ⟨D₀⟩, hρ⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hlt
  let D : C'.AdmissibleComparison false true (P (κ (g false))).conjugate
      (P (κ (g true))).conjugate I₀ ρ :=
    D₀.reindex g
  -- One exact near-minimal extension over `I₁`, then over the ambient `I`.
  let τ' : (I₁ \ I₀ : Set ℝ) → I₀ := fun t => σ ⟨t, t.2.1⟩
  have hτ' : ∀ t : (I₁ \ I₀ : Set ℝ), (t : ℝ) < τ' t := fun t =>
    lt_of_le_of_ne (hge ⟨t, t.2.1⟩) fun h => t.2.2 (h ▸ (τ' t).2)
  obtain ⟨E₁, hE₁, hold, hm⟩ := C'.exists_exact_near_minimal_extension
    (fun c => (P (κ (g c))).conjugate) h01 (fun c => h1.trans (hP (κ (g c))).fully) hC' τ' hτ'
  obtain ⟨E, -, hEr⟩ := MetricFlow.Correspondence.exists_exact_ambient_time_extension E₁ h1
  -- The accuracy step, then the exit to the intrinsic distance.
  obtain ⟨D'⟩ := hstep (fun c => κ (g c)) C' hC' E₁ hE₁ hold E hEr hσmono hge hfix hm D
    ((ENNReal.ofReal_lt_ofReal_iff hwr).mp hρ).le
  exact fDistance_le_of_family_comparison (fun c => P (κ (g c))) E D'

/-- Corrected journal Lemma 7.11 (`Lem_tot_bounded_I0I1`) with an explicit past depth.

The threshold `δ` depends only on `H, V`, the normalized depth `L`, the gap `gap` and
`ε`. It is chosen before every interval, scale, mass profile, sequence and pair of time
sets. Fix fully defined controlled pairs `P n` in `F^I_I(H, V, b, r)` with `b > 0` on
`(0, 1]`, and time sets `I₀ ⊆ I₁ ⊆ I` with `I₀` finite. Assume:
* (ii) printed: every `t ∈ I₁` has a least `t' ∈ I₀ ∩ [t, t + δ r²]`, whose
  mean-distance increment over `t` is at most `δ r` for every `n`;
* (ii) added: for `t ∉ I₀`, this `t'` lies in the past window
  `[sup I - L r², sup I - gap r²]`;
* (iii): `I \ I₁` is null measurable with volume at most `(ε r)²`.

Then a strictly increasing subsequence is pairwise within `ε r` in the intrinsic distance
retaining `I₁`.

Differences from print:
* the printed `δ(ε, H, V, b)` has no depth, and that depth-free form is refuted (S-9,
  independently verified by V-9; the project notes,
  the project notes);
* here `δ` does not depend on `b`, but it depends on `L` and `gap`;
* the past-window clause of (ii) is new;
* `I` is order-connected and bounded above;
* `I \ I₁` is assumed null measurable. The printed `|I \ I₁|` assumes this silently,
  and Definition 5.5 requires it of exceptional sets. The comparison constructed here
  has exceptional set exactly `I \ I₁`.

Hypothesis (iii) forces `gap ≤ ε²` when the top strip of `I` has length `gap r²`. The
times of `I₁ \ I₀` cannot lie above `sup I - gap r²`, so `I \ I₁` contains that strip up
to the finite set `I₀`. -/
theorem exists_threshold_subseq_pairwise_fDistance_le_on_past_window
    (H V L : NNReal) {gap ε : ℝ} (hgap : 0 < gap) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        {b : ℝ → ℝ} (_hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
        (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
        {I₀ I₁ : Set ℝ} (_hfin : I₀.Finite) (h01 : I₀ ⊆ I₁) (h1 : I₁ ⊆ I),
        (∀ t (ht : t ∈ I₁), ∃ t' : ℝ, ∃ ht' : IsLeast (I₀ ∩ Icc t (t + δ * r ^ 2)) t',
          (t ∉ I₀ → sSup I - (L : ℝ) * r ^ 2 ≤ t' ∧ t' ≤ sSup I - gap * r ^ 2) ∧
          ∀ n, (P n).conjugate.meanDistance ⟨t', (hP n).fully (h1 (h01 ht'.1.1))⟩ -
            (P n).conjugate.meanDistance ⟨t, (hP n).fully (h1 ht)⟩ ≤ δ * r) →
        NullMeasurableSet (I \ I₁) volume →
        volume (I \ I₁) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∃ κ : ℕ → ℕ, StrictMono κ ∧
          ∀ i j, (P (κ i)).fDistance (P (κ j)) I₁ ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_threshold_for_ambient_comparisons_on_past_window.{u, u} H V L hgap hε
  refine ⟨δ, hδ, ?_⟩
  intro I hI hbounded r hr b hb P hP I₀ I₁ hfin h01 h1 hstep hmeas hvol
  choose τ₀ hτ₀ hwin₀ hmean₀ using hstep
  let σ : I₁ → I₀ := fun t => ⟨τ₀ t t.2, (hτ₀ t t.2).1.1⟩
  have hempty : I₁ \ (I₁ ∪ I₀) = ∅ := sdiff_eq_empty.mpr subset_union_left
  refine exists_subseq_pairwise_fDistance_le_of_step hI hbounded hr hb P hP hfin h01 h1 hδ σ
    (fun t => hτ₀ t t.2) ?_
  -- The depth-restricted Lemma 7.9 step on `A = G = I₁`, `B = I₀`: no exceptional time in `I₁`.
  intro g C hC E hE hold Ehat hEhat hσ hge hfix hnear ρ D hρ
  obtain ⟨D', -⟩ := hacc hI hbounded hr (fun c => P (g c)) (fun c => hP (g c)) h1 h01 subset_rfl
    C hC E hE hold Ehat hEhat σ hσ hge hfix hnear
    (fun t _ _ => sub_le_iff_le_add'.mpr (hτ₀ t t.2).1.2.2) (fun t _ ht => hwin₀ t t.2 ht)
    (fun t _ _ c => hmean₀ t t.2 (g c)) (by rw [hempty]; exact nullMeasurableSet_empty) hmeas
    (by rw [hempty, measure_empty, add_zero]; exact hvol) D hρ
  exact ⟨D'.monoRetained subset_union_left⟩

/-- Corrected journal Lemma 7.11 in the top-split order, with a terminal-strip branch.

A terminal threshold `δT` is chosen first, depending only on `H, V`, the mass profile `b`
(positive on `(0, 1]`) and `ε`. Then for every depth `L` and gap `gap` a window threshold
`δ ≤ δT` is chosen. Both come before every interval, scale, sequence and pair of time
sets. Fix fully defined controlled pairs `P n` in `F^I_I(H, V, b, r)` and time sets
`I₀ ⊆ I₁ ⊆ I` with `I₀` finite. Every `t ∈ I₁` has a least `t' ∈ I₀ ∩ [t, t + δT r²]`.
For `t ∉ I₀`, one of three branches holds:
* window: `t' - t ≤ δ r²`, `t'` lies in `[sup I - L r², sup I - gap r²]`, and every
  mean-distance increment from `t` to `t'` is at most `δ r`;
* terminal: `t' = sup I`, with increments from `t` to `t'` at most `δT r`;
* strip: `sup I ∈ I`, `sup I - t ≤ δT r²`, and the increments from `t` and from `t'`
  to `sup I` are at most `δT r`.

The terminal branch is a special case of the strip branch, kept for convenience: if
`t' = sup I`, then `sup I = t' ∈ I₀ ⊆ I`, `sup I - t ≤ δT r²` because `t' ≤ t + δT r²`, the
increment from `t` to `sup I` is the given one, and the increment from `t'` to `sup I` is `0`.

If `I \ I₁` is null measurable with volume at most `(ε r)²`, a strictly increasing
subsequence is pairwise within `ε r` in the intrinsic distance retaining `I₁`.

This is the ordering (`δT` first, then `δ ≤ δT`) of the two-branch ambient step
`exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip`, which the proof applies;
that step is built on P-C's
`exists_threshold_for_extension_comparisons_on_past_window_or_top_strip_split`. When
`sup I ∈ I`, new times near the top may round into the terminal strip, so `I₁` may contain a
full neighbourhood of the top and the restriction `gap ≤ ε²` of
`exists_threshold_subseq_pairwise_fDistance_le_on_past_window` disappears. Away from the top,
the window branch keeps an explicit depth `L`. The printed depth-free `δ(ε, H, V, b)` of Lemma
7.11 is refuted (S-9, independently verified by V-9; the project notes,
the project notes). As in the past-window form, null
measurability of `I \ I₁` is the explicit form of what the printed `|I \ I₁|` assumes silently.

The strip branch's increments to `sup I` (from `t` and from `t'`) are NOT implied by
printed (ii). Reviewer R-Z exhibited a class member over `I = I₁ = [0, 1]` for which
printed (ii) holds with all increments zero, yet no branch applies at one new time
(the project notes, probe `RZStripGap.strip_hypothesis_not_implied`). Printed
Lemma 7.9 assumes `sup (I₁ \ I₀) < sup I - ε r²`, so the printed derivation of 7.11 does not
cover that configuration either. -/
theorem exists_threshold_subseq_pairwise_fDistance_le_on_past_window_or_top_strip
    (H V : NNReal) (b : ℝ → ℝ) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δT : ℝ, 0 < δT ∧ ∀ (L : NNReal) {gap : ℝ}, 0 < gap → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δT ∧
      ∀ {I : Set ℝ} (_hI : OrdConnected I) (_hbounded : BddAbove I) {r : ℝ} (_hr : 0 < r)
        (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r)
        {I₀ I₁ : Set ℝ} (_hfin : I₀.Finite) (h01 : I₀ ⊆ I₁) (h1 : I₁ ⊆ I),
        (∀ t (ht : t ∈ I₁), ∃ t' : ℝ, ∃ ht' : IsLeast (I₀ ∩ Icc t (t + δT * r ^ 2)) t',
          t ∉ I₀ →
            (t' - t ≤ δ * r ^ 2 ∧
              (sSup I - (L : ℝ) * r ^ 2 ≤ t' ∧ t' ≤ sSup I - gap * r ^ 2) ∧
              ∀ n, (P n).conjugate.meanDistance ⟨t', (hP n).fully (h1 (h01 ht'.1.1))⟩ -
                (P n).conjugate.meanDistance ⟨t, (hP n).fully (h1 ht)⟩ ≤ δ * r) ∨
            (t' = sSup I ∧
              ∀ n, (P n).conjugate.meanDistance ⟨t', (hP n).fully (h1 (h01 ht'.1.1))⟩ -
                (P n).conjugate.meanDistance ⟨t, (hP n).fully (h1 ht)⟩ ≤ δT * r) ∨
            (∃ hT : sSup I ∈ I, sSup I - t ≤ δT * r ^ 2 ∧
              ∀ n, (P n).conjugate.meanDistance ⟨sSup I, (hP n).fully hT⟩ -
                  (P n).conjugate.meanDistance ⟨t, (hP n).fully (h1 ht)⟩ ≤ δT * r ∧
                (P n).conjugate.meanDistance ⟨sSup I, (hP n).fully hT⟩ -
                  (P n).conjugate.meanDistance ⟨t', (hP n).fully (h1 (h01 ht'.1.1))⟩ ≤
                    δT * r)) →
        NullMeasurableSet (I \ I₁) volume →
        volume (I \ I₁) ≤ ENNReal.ofReal ((ε * r) ^ 2) →
        ∃ κ : ℕ → ℕ, StrictMono κ ∧
          ∀ i j, (P (κ i)).fDistance (P (κ j)) I₁ ≤ ENNReal.ofReal (ε * r) := by
  obtain ⟨δT, hδT, hsplit⟩ :=
    exists_threshold_for_ambient_comparisons_on_past_window_or_top_strip.{u, u} H V b
      (fun a ha => hb a (Ioo_subset_Ioc_self ha)) hε
  refine ⟨δT, hδT, fun L gap hgap => ?_⟩
  obtain ⟨δ, hδ, hδδT, hacc⟩ := hsplit L hgap
  refine ⟨δ, hδ, hδδT, ?_⟩
  intro I hI hbounded r hr P hP I₀ I₁ hfin h01 h1 hstep hmeas hvol
  choose τ₀ hτ₀ hcase₀ using hstep
  let σ : I₁ → I₀ := fun t => ⟨τ₀ t t.2, (hτ₀ t t.2).1.1⟩
  have hempty : I₁ \ (I₁ ∪ I₀) = ∅ := sdiff_eq_empty.mpr subset_union_left
  refine exists_subseq_pairwise_fDistance_le_of_step hI hbounded hr hb P hP hfin h01 h1 hδT σ
    (fun t => hτ₀ t t.2) ?_
  -- The two-branch Lemma 7.9 step on `A = G = I₁`, `B = I₀`: no exceptional time in `I₁`.
  intro g C hC E hE hold Ehat hEhat hσ hge hfix hnear ρ D hρ
  refine (hacc hI hbounded hr (fun c => P (g c)) (fun c => hP (g c)) h1 h01 subset_rfl
    C hC E hE hold Ehat hEhat σ hσ hge hfix hnear (fun t _ ht => ?_)
    (by rw [hempty]; exact nullMeasurableSet_empty) hmeas
    (by rw [hempty, measure_empty, add_zero]; exact hvol) D hρ).elim
    fun D' _ => ⟨D'.monoRetained subset_union_left⟩
  rcases hcase₀ t t.2 ht with ⟨h₁, hw, hm⟩ | ⟨htop, hm⟩ | ⟨hT, h₂, hm⟩
  · exact Or.inl ⟨h₁, hw, fun c => hm (g c)⟩
  · -- The terminal branch is the case `t' = sup I` of the strip branch.
    have hT : sSup I ∈ I := by
      rw [← htop]
      exact h1 (h01 (σ t).2)
    have heq (c : Bool) : (P (g c)).conjugate.meanDistance ⟨sSup I, (hP (g c)).fully hT⟩ =
        (P (g c)).conjugate.meanDistance ⟨σ t, (hP (g c)).fully (h1 (h01 (σ t).2))⟩ :=
      congrArg (P (g c)).conjugate.meanDistance (Subtype.ext htop.symm)
    refine Or.inr ⟨hT, ?_, fun c => ⟨?_, ?_⟩⟩
    · have h₃ := (hτ₀ t t.2).1.2.2
      rw [htop] at h₃
      linarith
    · rw [heq c]
      exact hm (g c)
    · rw [heq c, sub_self]
      exact (mul_pos hδT hr).le
  · exact Or.inr ⟨hT, h₂, fun c => hm (g c)⟩

end Bamler.MetricFlowPair
