/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceBackwardTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceCouplingTransfer
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
/-!
# Time-wise convergence at finitely many times is convergence retaining all of them

In journal Definition 6.1 (Inventiones 2023) the convergence of metric flow pairs within a
correspondence is *time-wise at `t`* if it holds after adding `t` to the retained set. This
module proves that, in ONE correspondence, time-wise convergence at each time of a finite set
`F` (or at one new time and retention of a finite set) is convergence retaining all of `F`,
for H-concentrated flows over an interval. This is the step that turns the per-time hypothesis
of the uniqueness clause of journal Theorem 7.7 into one comparison sequence retaining any
prescribed finite set.

The comparison-level construction `AdmissibleComparison.insertTime` takes a comparison retaining
`J` and a comparison retaining `{t₂}`, both of radius `r`, in the same correspondence. It keeps
the first family of couplings, uses the second coupling at `t₂`, and declares exceptional a strip
of width `δ` on both sides of `t₂`. A cross pair `(s, t₂)` or `(t₂, t)` is controlled through an
intermediate time `c` within `δ` below the later time at which both comparisons are good:

* the later coupling is transported backward to `c` by the independent product of the two
  backward kernels; the averaged earlier-row cost changes by at most the two square-root
  concentration errors, in BOTH directions (`lintegral_kernelTransportCost_le_backward_parallel`
  is the reverse of the existing `lintegral_kernelTransportCost_backward_parallel_le`);
* at `c` the transported coupling and the other comparison's coupling have the same marginals,
  so journal Lemma 5.16 compares their averaged kernel costs.

The resulting radius is `3 r + 2 √(H₁ δ) + 2 √(H₂ δ)`, and the exceptional volume grows by at
most `2 δ`. With `δ = 3 r²` both tend to zero with `r`. No completeness, separability or
measurability of the correspondence beyond its definition is used.
-/
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-- Reverse form of `lintegral_parallelComp_le_add_cost`: if a cost `c` on the original pairs is
pointwise at most a row error, a transported cost `b` and a second row error, then the averaged
cost of a probability coupling is at most the averaged transported cost of its independent
parallel pushforward plus the two uniform row errors. Infinite costs are allowed. -/
theorem lintegral_le_add_parallelComp_cost
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (q : Measure (X × Y)) [IsProbabilityMeasure q]
    (κ : Kernel X X') (η : Kernel Y Y') [IsMarkovKernel κ] [IsMarkovKernel η]
    (c : X × Y → ℝ≥0∞) (b : X' × Y' → ℝ≥0∞) (hb : Measurable b)
    (a : X → X' → ℝ≥0∞) (ha : ∀ x, Measurable (a x))
    (d : Y → Y' → ℝ≥0∞) (hd : ∀ y, Measurable (d y))
    {A D : ℝ≥0∞} (hA : ∀ x, (∫⁻ x', a x x' ∂κ x) ≤ A)
    (hD : ∀ y, (∫⁻ y', d y y' ∂η y) ≤ D)
    (htri : ∀ x y x' y', c (x, y) ≤ a x x' + b (x', y') + d y y') :
    (∫⁻ z, c z ∂q) ≤ A + (∫⁻ z, b z ∂(κ ∥ₖ η) ∘ₘ q) + D := by
  rw [lintegral_parallelComp q κ η b hb]
  have hp (z : X × Y) :
      c z ≤ A + (∫⁻ x, ∫⁻ y, b (x, y) ∂η z.2 ∂κ z.1) + D := by
    calc
      c z = ∫⁻ _x, ∫⁻ _y, c z ∂η z.2 ∂κ z.1 := by
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x, ∫⁻ y, a z.1 x + b (x, y) + d z.2 y ∂η z.2 ∂κ z.1 :=
        lintegral_mono fun x => lintegral_mono fun y => htri z.1 z.2 x y
      _ = (∫⁻ x, a z.1 x ∂κ z.1) + (∫⁻ x, ∫⁻ y, b (x, y) ∂η z.2 ∂κ z.1) +
          ∫⁻ y, d z.2 y ∂η z.2 := by
        have hin (x : X') : (∫⁻ y, a z.1 x + b (x, y) + d z.2 y ∂η z.2) =
            (a z.1 x + ∫⁻ y, b (x, y) ∂η z.2) + ∫⁻ y, d z.2 y ∂η z.2 := by
          rw [lintegral_add_right _ (hd z.2), lintegral_add_left measurable_const]
          simp only [lintegral_const, measure_univ, mul_one]
        simp_rw [hin]
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (ha z.1)]
        simp only [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add (add_le_add (hA z.1) le_rfl) (hD z.2)
  apply (lintegral_mono hp).trans_eq
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const]
  simp only [lintegral_const, measure_univ, mul_one]

end MeasureTheory.Measure

namespace MeasureTheory

/-- An interval of length `δ` inside `K`, where `W` has null complement, contains a point of `W`
outside two sets of total volume below `δ`. -/
theorem exists_mem_Ioo_of_volume_lt {K W E₁ E₂ : Set ℝ} {b δ : ℝ}
    (hK : Ioo (b - δ) b ⊆ K) (hnull : volume (K \ W) = 0)
    (hvol : volume E₁ + volume E₂ < ENNReal.ofReal δ) :
    ∃ c ∈ Ioo (b - δ) b, c ∈ W ∧ c ∉ E₁ ∧ c ∉ E₂ := by
  by_contra hcon
  push Not at hcon
  have hsub : Ioo (b - δ) b ⊆ (K \ W) ∪ E₁ ∪ E₂ := by
    intro c hc
    by_cases hcW : c ∈ W
    · by_cases hc₁ : c ∈ E₁
      · exact Or.inl (Or.inr hc₁)
      · exact Or.inr (hcon c hc hcW hc₁)
    · exact Or.inl (Or.inl ⟨hK hc, hcW⟩)
  have h := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioo, show b - (b - δ) = δ by ring] at h
  have h' : volume ((K \ W) ∪ E₁ ∪ E₂) ≤ volume E₁ + volume E₂ :=
    (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (by rw [hnull, zero_add])) le_rfl)
  exact absurd (h.trans h') (not_le.mpr hvol)

end MeasureTheory

namespace Bamler.MetricFlow.Correspondence
universe u v w

/-- Reverse backward transfer of correspondence couplings: the averaged earlier-row cost of a
terminal coupling at `T` is at most the averaged earlier-row cost at the intermediate time `t` of
its independent backward-kernel pushforward, plus the two exact square-root concentration
errors. This is the converse of `lintegral_kernelTransportCost_backward_parallel_le`. -/
theorem lintegral_kernelTransportCost_le_backward_parallel
    {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
    (C : Correspondence.{u, v} F A) (i j : ι) (s t T : C.commonTimes i j)
    (hst : s ≤ t) (htT : t ≤ T) {H₁ H₂ : NNReal}
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    (q : Measure ((F i).Slice (C.leftTime i j T) × (F j).Slice (C.rightTime i j T)))
    [IsProbabilityMeasure q] :
    (∫⁻ z, C.kernelTransportCost i j s T (hst.trans htT) z ∂q) ≤
      ENNReal.ofReal ((H₁ : ℝ) * ((T : ℝ) - t)) ^ (1 / (2 : ℝ)) +
      (∫⁻ z, C.kernelTransportCost i j s t hst z ∂
        ((F i).kernel (C.leftTime i j t) (C.leftTime i j T) htT ∥ₖ
          (F j).kernel (C.rightTime i j t) (C.rightTime i j T) htT) ∘ₘ q) +
      ENNReal.ofReal ((H₂ : ℝ) * ((T : ℝ) - t)) ^ (1 / (2 : ℝ)) := by
  let a (x : (F i).Slice (C.leftTime i j T)) (y : (F i).Slice (C.leftTime i j t)) :=
    wassersteinOnePrimal ((F i).kernelProbability (C.leftTime i j s)
      (C.leftTime i j t) hst y) ((F i).kernelProbability (C.leftTime i j s)
        (C.leftTime i j T) (hst.trans htT) x)
  let d (x : (F j).Slice (C.rightTime i j T)) (y : (F j).Slice (C.rightTime i j t)) :=
    wassersteinOnePrimal ((F j).kernelProbability (C.rightTime i j s)
      (C.rightTime i j t) hst y) ((F j).kernelProbability (C.rightTime i j s)
        (C.rightTime i j T) (hst.trans htT) x)
  have ha (x : (F i).Slice (C.leftTime i j T)) : Measurable (a x) :=
    (F i).measurable_wassersteinOnePrimal_kernel_to_kernel (C.leftTime i j s)
      (C.leftTime i j t) (C.leftTime i j T) hst (hst.trans htT) x
  have hd (x : (F j).Slice (C.rightTime i j T)) : Measurable (d x) :=
    (F j).measurable_wassersteinOnePrimal_kernel_to_kernel (C.rightTime i j s)
      (C.rightTime i j t) (C.rightTime i j T) hst (hst.trans htT) x
  apply Measure.lintegral_le_add_parallelComp_cost q _ _
    (C.kernelTransportCost i j s T (hst.trans htT)) (C.kernelTransportCost i j s t hst)
    (C.measurable_kernelTransportCost i j s t hst) a ha d hd
    (fun x => (F i).lintegral_wassersteinOnePrimal_kernel_le_sqrt_time hH₁
      (C.leftTime i j s) (C.leftTime i j t) (C.leftTime i j T) hst htT x)
    (fun x => (F j).lintegral_wassersteinOnePrimal_kernel_le_sqrt_time hH₂
      (C.rightTime i j s) (C.rightTime i j t) (C.rightTime i j T) hst htT x)
  intro x y x' y'
  let α := (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j t) hst x'
  let α₀ := (F i).kernelProbability (C.leftTime i j s) (C.leftTime i j T) (hst.trans htT) x
  let β := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j t) hst y'
  let β₀ := (F j).kernelProbability (C.rightTime i j s) (C.rightTime i j T) (hst.trans htT) y
  let f := C.embedding i ⟨s, s.2.1⟩
  let g := C.embedding j ⟨s, s.2.2⟩
  have hf : Isometry f := C.isometry_embedding i _
  have hg : Isometry g := C.isometry_embedding j _
  change wassersteinOnePrimal (α₀.map f) (β₀.map g) ≤
    wassersteinOnePrimal α α₀ + wassersteinOnePrimal (α.map f) (β.map g) +
      wassersteinOnePrimal β β₀
  calc
    _ ≤ wassersteinOnePrimal (α₀.map f) (α.map f) +
        wassersteinOnePrimal (α.map f) (β₀.map g) :=
      wassersteinOnePrimal_map_triangle _ _ _ hf hf hg
    _ ≤ wassersteinOnePrimal (α₀.map f) (α.map f) +
        (wassersteinOnePrimal (α.map f) (β.map g) +
          wassersteinOnePrimal (β.map g) (β₀.map g)) :=
      add_le_add le_rfl (wassersteinOnePrimal_map_triangle _ _ _ hf hg hg)
    _ = _ := by
      rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ hf,
        wassersteinOnePrimal_map_eq_of_complete_source _ _ hg,
        wassersteinOnePrimal_comm α₀ α, add_assoc]


variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow}

/-- The square-root concentration error over an elapsed time at most `δ`. -/
private theorem ofReal_mul_rpow_half_le {H : NNReal} {x δ : ℝ} (hδ : 0 ≤ δ) (hx : x ≤ δ) :
    ENNReal.ofReal ((H : ℝ) * x) ^ (1 / (2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * δ)) := by
  calc
    _ ≤ ENNReal.ofReal ((H : ℝ) * δ) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx H.2))
        (by norm_num)
    _ = _ := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg (mul_nonneg H.2 hδ) (by norm_num)

/-- Comparison through an intermediate time. Let `q` be a coupling of the distinguished
probabilities at a terminal common time `T`, and `q'` one at an intermediate common time `c`
within `δ` below `T`. If `q'` has ambient cost and earlier-row cost from `s ≤ c` at most `r`, and
`q` has earlier-row cost from `c` at most `r`, then `q` has earlier-row cost from `s` at most
`3 r + 2 √(H₁ δ) + 2 √(H₂ δ)`. The proof transports `q` backward to `c` by the independent
product of the backward kernels and compares it with `q'` by journal Lemma 5.16. -/
theorem lintegral_kernelTransportCost_le_of_intermediate {H₁ H₂ : NNReal}
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    (s c T : C.commonTimes i j) (hsc : s ≤ c) (hcT : c ≤ T) {δ r : ℝ} (hδ : 0 ≤ δ)
    (hTc : (T : ℝ) - c ≤ δ)
    {q : Measure ((F i).Slice (C.leftTime i j T) × (F j).Slice (C.rightTime i j T))}
    (hq : q.IsCoupling (μ.probability (C.leftTime i j T)) (ν.probability (C.rightTime i j T)))
    {q' : Measure ((F i).Slice (C.leftTime i j c) × (F j).Slice (C.rightTime i j c))}
    (hq' : q'.IsCoupling (μ.probability (C.leftTime i j c)) (ν.probability (C.rightTime i j c)))
    (h₁ : (∫⁻ p, edist (C.embedding i ⟨c, c.2.1⟩ p.1) (C.embedding j ⟨c, c.2.2⟩ p.2) ∂q') ≤
      ENNReal.ofReal r)
    (h₂ : (∫⁻ p, C.kernelTransportCost i j s c hsc p ∂q') ≤ ENNReal.ofReal r)
    (h₃ : (∫⁻ p, C.kernelTransportCost i j c T hcT p ∂q) ≤ ENNReal.ofReal r) (hr : 0 ≤ r) :
    (∫⁻ p, C.kernelTransportCost i j s T (hsc.trans hcT) p ∂q) ≤
      ENNReal.ofReal (3 * r + 2 * Real.sqrt ((H₁ : ℝ) * δ) + 2 * Real.sqrt ((H₂ : ℝ) * δ)) := by
  have : IsProbabilityMeasure q := hq.isProbabilityMeasure
  let Pq := ((F i).kernel (C.leftTime i j c) (C.leftTime i j T) hcT ∥ₖ
    (F j).kernel (C.rightTime i j c) (C.rightTime i j T) hcT) ∘ₘ q
  have hPq : Pq.IsCoupling (μ.probability (C.leftTime i j c))
      (ν.probability (C.rightTime i j c)) :=
    C.isCoupling_backward_parallel i j c T hcT μ ν hq
  have hd : Measurable (fun p : (F i).Slice (C.leftTime i j c) ×
      (F j).Slice (C.rightTime i j c) =>
      edist (C.embedding i ⟨c, c.2.1⟩ p.1) (C.embedding j ⟨c, c.2.2⟩ p.2)) :=
    ((C.isometry_embedding i ⟨c, c.2.1⟩).continuous.comp continuous_fst).edist
      ((C.isometry_embedding j ⟨c, c.2.2⟩).continuous.comp continuous_snd) |>.measurable
  have e₁ := C.lintegral_kernelTransportCost_le_backward_parallel i j s c T hsc hcT hH₁ hH₂ q
  have e₂ := C.lintegral_kernelTransportCost_le_of_common_second i j s c hsc
    (μ.probability (C.leftTime i j c)) (μ.probability (C.leftTime i j c))
    (ν.probability (C.rightTime i j c)) hq' hPq
  rw [lintegral_add_left hd] at e₂
  have e₃ : (∫⁻ p, edist (C.embedding i ⟨c, c.2.1⟩ p.1) (C.embedding j ⟨c, c.2.2⟩ p.2) ∂Pq) =
      ∫⁻ p, C.kernelTransportCost i j c c le_rfl p ∂Pq :=
    lintegral_congr fun p => (C.kernelTransportCost_self i j c p).symm
  have e₄ := C.lintegral_kernelTransportCost_backward_parallel_le i j c c T le_rfl hcT hH₁ hH₂ q
  have hE₁ := ofReal_mul_rpow_half_le (H := H₁) hδ hTc
  have hE₂ := ofReal_mul_rpow_half_le (H := H₂) hδ hTc
  have ha := Real.sqrt_nonneg ((H₁ : ℝ) * δ)
  have hb := Real.sqrt_nonneg ((H₂ : ℝ) * δ)
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt ((H₁ : ℝ) * δ)) +
        ((ENNReal.ofReal r + ENNReal.ofReal r) +
          (ENNReal.ofReal (Real.sqrt ((H₁ : ℝ) * δ)) + ENNReal.ofReal r +
            ENNReal.ofReal (Real.sqrt ((H₂ : ℝ) * δ)))) +
        ENNReal.ofReal (Real.sqrt ((H₂ : ℝ) * δ)) := by
      refine e₁.trans (add_le_add (add_le_add hE₁ (e₂.trans ?_)) hE₂)
      rw [e₃]
      exact add_le_add (add_le_add h₁ h₂)
        (e₄.trans (add_le_add (add_le_add hE₁ h₃) hE₂))
    _ = _ := by
      rw [← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add ha hr,
        ← ENNReal.ofReal_add (add_nonneg ha hr) hb,
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add ha (by linarith), ← ENNReal.ofReal_add (by linarith) hb]
      congr 1
      ring

/-- **Insert one retained time into a comparison.** In one correspondence of H-concentrated flows,
let `B₁` retain `J` and `B₂` retain `{t₂}`, both with radius `r`. Keep the couplings of `B₁`, use
the coupling of `B₂` at `t₂`, and declare exceptional the times of a null-measurable set `W ⊆ A`
(containing every good time of `B₁`) within `δ` of `t₂`, except `t₂` itself. If no other time
of `J` is that close to `t₂`, and every interval of length `δ` below a later common time contains
a time good for both comparisons, the result retains `insert t₂ J` with radius `R`, provided
`r² + 2δ ≤ R²` and `3r + 2√(H₁δ) + 2√(H₂δ) ≤ R`. Its exceptional set is exactly
`(B₁.exceptional ∪ (Ioo (t₂ - δ) (t₂ + δ) ∩ W)) \ {t₂}`. -/
noncomputable def AdmissibleComparison.insertTime {H₁ H₂ : NNReal}
    {J : Set ℝ} {r : ℝ} (B₁ : C.AdmissibleComparison i j μ ν J r) {t₂ : ℝ}
    (B₂ : C.AdmissibleComparison i j μ ν {t₂} r)
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    {W : Set ℝ} (hW : NullMeasurableSet W)
    (hWA : W ⊆ A) (hcover : A \ B₁.exceptional ⊆ W) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ t ∈ J, t ∈ Ioo (t₂ - δ) (t₂ + δ) → t = t₂)
    (hmid : ∀ a b : ℝ, a ∈ C.commonTimes i j → b ∈ C.commonTimes i j → a + δ ≤ b →
      ∃ c ∈ Ioo (b - δ) b, c ∈ A ∧ c ∉ B₁.exceptional ∧ c ∉ B₂.exceptional)
    (hvol : r ^ 2 + 2 * δ ≤ R ^ 2)
    (hcost : 3 * r + 2 * Real.sqrt ((H₁ : ℝ) * δ) + 2 * Real.sqrt ((H₂ : ℝ) * δ) ≤ R) :
    C.AdmissibleComparison i j μ ν (insert t₂ J) R := by
  classical
  have ht₂ : t₂ ∈ A \ B₂.exceptional := B₂.retained rfl
  have hr := B₁.positive
  have hRr : r ≤ R := by
    have := Real.sqrt_nonneg ((H₁ : ℝ) * δ)
    have := Real.sqrt_nonneg ((H₂ : ℝ) * δ)
    linarith
  let E : Set ℝ := (B₁.exceptional ∪ (Ioo (t₂ - δ) (t₂ + δ) ∩ W)) \ {t₂}
  have hgood (t : ℝ) (ht : t ∈ A \ E) (hne : t ≠ t₂) :
      t ∈ A \ B₁.exceptional ∧ t ∉ Ioo (t₂ - δ) (t₂ + δ) := by
    have h1 : t ∉ B₁.exceptional := fun h => ht.2 ⟨Or.inl h, hne⟩
    refine ⟨⟨ht.1, h1⟩, fun h => ht.2 ⟨Or.inr ⟨h, hcover ⟨ht.1, h1⟩⟩, hne⟩⟩
  have hgood₂ (t : ℝ) (ht : t ∈ A \ E) (h : t = t₂) : t ∈ A \ B₂.exceptional := h ▸ ht₂
  have hdef : A \ E ⊆ C.commonTimes i j := fun t ht => by
    by_cases h : t = t₂
    · exact B₂.defined (hgood₂ t ht h)
    · exact B₁.defined (hgood t ht h).1
  let q : ∀ t : (A \ E : Set ℝ), Measure ((F i).Slice (C.leftTime i j ⟨t, hdef t.2⟩) ×
      (F j).Slice (C.rightTime i j ⟨t, hdef t.2⟩)) := fun t =>
    if h : (t : ℝ) = t₂ then B₂.coupling ⟨t, hgood₂ t t.2 h⟩
    else B₁.coupling ⟨t, (hgood t t.2 h).1⟩
  have hq₂ (t : (A \ E : Set ℝ)) (h : (t : ℝ) = t₂) :
      q t = B₂.coupling ⟨t, hgood₂ t t.2 h⟩ := dite_eq_left h
  have hq₁ (t : (A \ E : Set ℝ)) (h : (t : ℝ) ≠ t₂) :
      q t = B₁.coupling ⟨t, (hgood t t.2 h).1⟩ := dite_eq_right h
  refine
    { positive := hr.trans_le hRr
      exceptional := E
      measurable_exceptional :=
        (B₁.measurable_exceptional.union (measurableSet_Ioo.nullMeasurableSet.inter hW)).diff
          (measurableSet_singleton t₂).nullMeasurableSet
      exceptional_subset := fun t ht => ht.1.elim (fun h => B₁.exceptional_subset h)
        (fun h => hWA h.2)
      retained := ?_
      defined := hdef
      coupling := q
      isCoupling := ?_
      volume_le := ?_
      kernel_cost_le := ?_ }
  · intro t ht
    rcases ht with rfl | ht
    · exact ⟨ht₂.1, fun h => h.2 rfl⟩
    · refine ⟨(B₁.retained ht).1, fun h => h.2 ?_⟩
      rcases h.1 with h' | h'
      · exact ((B₁.retained ht).2 h').elim
      · exact hsep t ht h'.1
  · intro t
    by_cases h : (t : ℝ) = t₂
    · rw [hq₂ t h]
      exact B₂.isCoupling _
    · rw [hq₁ t h]
      exact B₁.isCoupling _
  · calc
      volume E ≤ volume (B₁.exceptional ∪ (Ioo (t₂ - δ) (t₂ + δ) ∩ W)) :=
        measure_mono sdiff_subset
      _ ≤ volume B₁.exceptional + volume (Ioo (t₂ - δ) (t₂ + δ)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_mono inter_subset_left))
      _ ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (2 * δ) := by
        refine add_le_add B₁.volume_le ?_
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (r ^ 2 + 2 * δ) :=
        (ENNReal.ofReal_add (sq_nonneg r) (by linarith)).symm
      _ ≤ ENNReal.ofReal (R ^ 2) := ENNReal.ofReal_le_ofReal hvol
  · intro s t hst
    have hrR : ENNReal.ofReal r ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hRr
    by_cases hs : (s : ℝ) = t₂ <;> by_cases ht : (t : ℝ) = t₂
    · rw [hq₂ t ht]
      exact (B₂.kernel_cost_le ⟨s, hgood₂ s s.2 hs⟩ ⟨t, hgood₂ t t.2 ht⟩ hst).trans hrR
    · -- the new time `t₂ = s` below a later good time `t` of the first comparison
      have hgt := hgood t t.2 ht
      have hlt : (s : ℝ) < t := lt_of_le_of_ne hst (fun h => ht (h ▸ hs))
      have hle : t₂ + δ ≤ t := by
        by_contra hcon
        exact hgt.2 ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hcA, hc₁, hc₂⟩ := hmid t₂ t (B₂.defined ht₂) (hdef t.2) hle
      have hcd : c ∈ C.commonTimes i j := B₁.defined ⟨hcA, hc₁⟩
      have hsc : (⟨s, hdef s.2⟩ : C.commonTimes i j) ≤ ⟨c, hcd⟩ := by
        change (s : ℝ) ≤ c
        linarith [hc.1]
      have hct : (⟨c, hcd⟩ : C.commonTimes i j) ≤ ⟨t, hdef t.2⟩ := by
        change c ≤ (t : ℝ)
        exact hc.2.le
      rw [hq₁ t ht]
      refine (lintegral_kernelTransportCost_le_of_intermediate hH₁ hH₂ ⟨s, hdef s.2⟩ ⟨c, hcd⟩
        ⟨t, hdef t.2⟩ hsc hct hδ (by change (t : ℝ) - c ≤ δ; linarith [hc.1])
        (B₁.isCoupling ⟨t, hgt.1⟩) (B₂.isCoupling ⟨c, hcA, hc₂⟩)
        (B₂.coupling_cost_le ⟨c, hcA, hc₂⟩)
        (B₂.kernel_cost_le ⟨s, hgood₂ s s.2 hs⟩ ⟨c, hcA, hc₂⟩ hsc)
        (B₁.kernel_cost_le ⟨c, hcA, hc₁⟩ ⟨t, hgt.1⟩ hct) hr.le).trans ?_
      exact ENNReal.ofReal_le_ofReal hcost
    · -- a good time `s` of the first comparison below the new time `t = t₂`
      have hgs := hgood s s.2 hs
      have hlt : (s : ℝ) < t := lt_of_le_of_ne hst (fun h => hs (h.trans ht))
      have hle : (s : ℝ) + δ ≤ t₂ := by
        by_contra hcon
        exact hgs.2 ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hcA, hc₁, hc₂⟩ := hmid s t₂ (hdef s.2) (B₂.defined ht₂) hle
      have hcd : c ∈ C.commonTimes i j := B₁.defined ⟨hcA, hc₁⟩
      have hsc : (⟨s, hdef s.2⟩ : C.commonTimes i j) ≤ ⟨c, hcd⟩ := by
        change (s : ℝ) ≤ c
        linarith [hc.1]
      have hct : (⟨c, hcd⟩ : C.commonTimes i j) ≤ ⟨t, hdef t.2⟩ := by
        change c ≤ (t : ℝ)
        rw [ht]
        exact hc.2.le
      rw [hq₂ t ht]
      refine (lintegral_kernelTransportCost_le_of_intermediate hH₁ hH₂ ⟨s, hdef s.2⟩ ⟨c, hcd⟩
        ⟨t, hdef t.2⟩ hsc hct hδ (by change (t : ℝ) - c ≤ δ; rw [ht]; linarith [hc.1])
        (B₂.isCoupling ⟨t, hgood₂ t t.2 ht⟩) (B₁.isCoupling ⟨c, hcA, hc₁⟩)
        (B₁.coupling_cost_le ⟨c, hcA, hc₁⟩)
        (B₁.kernel_cost_le ⟨s, hgs.1⟩ ⟨c, hcA, hc₁⟩ hsc)
        (B₂.kernel_cost_le ⟨c, hcA, hc₂⟩ ⟨t, hgood₂ t t.2 ht⟩ hct) hr.le).trans ?_
      exact ENNReal.ofReal_le_ofReal hcost
    · rw [hq₁ t ht]
      exact (B₁.kernel_cost_le ⟨s, (hgood s s.2 hs).1⟩ ⟨t, (hgood t t.2 ht).1⟩ hst).trans hrR

/-- The inserted comparison declares exceptional exactly the old exceptional times and the strip
around the new time, except the new time itself. -/
@[simp] theorem AdmissibleComparison.insertTime_exceptional {H₁ H₂ : NNReal}
    {J : Set ℝ} {r : ℝ} (B₁ : C.AdmissibleComparison i j μ ν J r) {t₂ : ℝ}
    (B₂ : C.AdmissibleComparison i j μ ν {t₂} r)
    (hH₁ : (F i).IsHConcentrated H₁) (hH₂ : (F j).IsHConcentrated H₂)
    {W : Set ℝ} (hW : NullMeasurableSet W)
    (hWA : W ⊆ A) (hcover : A \ B₁.exceptional ⊆ W) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ t ∈ J, t ∈ Ioo (t₂ - δ) (t₂ + δ) → t = t₂)
    (hmid : ∀ a b : ℝ, a ∈ C.commonTimes i j → b ∈ C.commonTimes i j → a + δ ≤ b →
      ∃ c ∈ Ioo (b - δ) b, c ∈ A ∧ c ∉ B₁.exceptional ∧ c ∉ B₂.exceptional)
    (hvol : r ^ 2 + 2 * δ ≤ R ^ 2)
    (hcost : 3 * r + 2 * Real.sqrt ((H₁ : ℝ) * δ) + 2 * Real.sqrt ((H₂ : ℝ) * δ) ≤ R) :
    (B₁.insertTime B₂ hH₁ hH₂ hW hWA hcover hδ hsep hmid hvol hcost).exceptional =
      (B₁.exceptional ∪ (Ioo (t₂ - δ) (t₂ + δ) ∩ W)) \ {t₂} := rfl

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ}

/-- **Time-wise convergence on compact time-intervals at one more time.** For H-concentrated
pairs over an interval limit domain, convergence on compact time-intervals within ONE
correspondence retaining a finite set `J`, together with time-wise convergence at `t` in the
same correspondence, is convergence retaining `insert t J`. -/
theorem ConvergesWithinOnCompacts.insert {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {t : ℝ}
    {H : NNReal} (hP : ∀ o, (P o).flow.IsHConcentrated H)
    (hJ : ConvergesWithinOnCompacts P C J) (hJf : J.Finite)
    (ht : ConvergesWithinOnCompacts P C {t}) :
    ConvergesWithinOnCompacts P C (insert t J) := by
  by_cases htJ : t ∈ J
  · rwa [insert_eq_of_mem htJ]
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hJf.isClosed.isOpen_compl t htJ
  rw [Real.ball_eq_Ioo] at hball
  refine (convergesWithinOnCompacts_iff P C _).mpr fun a b hab =>
    ⟨(hJ a b hab).1, (hJ a b hab).2.1.mono fun _ h => h.1, ?_⟩
  by_cases hta : t ∈ Icc a b
  swap
  · rw [insert_inter_of_notMem hta]
    exact (hJ a b hab).2.2
  rw [insert_inter_of_mem hta]
  have hJ' := (hJ a b hab).2.2
  have ht' := (ht a b hab).2.2
  rw [singleton_inter_of_mem hta] at ht'
  have hnullA : volume (Icc a b \ A) = 0 := (hJ a b hab).1
  set W : Set ℝ := A ∩ Icc a b with hWdef
  have hW : NullMeasurableSet W := by
    have h := (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet.diff
      (NullMeasurableSet.of_null hnullA)
    rwa [sdiff_sdiff_right_self, inter_comm] at h
  have hKW : volume (Icc a b \ W) = 0 := by
    rwa [hWdef, sdiff_inter_self_eq_sdiff]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε', -, hε'pos, hε'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hε'0 : 0 < ε' := ENNReal.ofReal_pos.mp hε'pos
  set K : ℝ := 3 + 4 * Real.sqrt (3 * (H : ℝ)) with hKdef
  have hK : 0 < K := by positivity
  set r : ℝ := min (ε' / K) (Real.sqrt (δ₀ / 3)) with hrdef
  have hr : 0 < r := lt_min (div_pos hε'0 hK) (Real.sqrt_pos.mpr (by positivity))
  have hrK : K * r ≤ ε' := by
    have := min_le_left (ε' / K) (Real.sqrt (δ₀ / 3))
    rw [← hrdef] at this
    calc K * r ≤ K * (ε' / K) := mul_le_mul_of_nonneg_left this hK.le
      _ = ε' := by field_simp
  have hrδ : 3 * r ^ 2 ≤ δ₀ := by
    have h1 := min_le_right (ε' / K) (Real.sqrt (δ₀ / 3))
    rw [← hrdef] at h1
    have h2 : r ^ 2 ≤ δ₀ / 3 := by
      calc r ^ 2 ≤ Real.sqrt (δ₀ / 3) ^ 2 := pow_le_pow_left₀ hr.le h1 2
        _ = δ₀ / 3 := Real.sq_sqrt (by positivity)
    linarith
  filter_upwards [hJ'.eventually_lt_const (ENNReal.ofReal_pos.mpr hr),
    ht'.eventually_lt_const (ENNReal.ofReal_pos.mpr hr)] with n h₁ h₂
  obtain ⟨r₁, ⟨B₁⟩, hr₁⟩ := fDistanceWithin_lt_iff.mp h₁
  obtain ⟨r₂, ⟨B₂⟩, hr₂⟩ := fDistanceWithin_lt_iff.mp h₂
  have hr₁r : r₁ ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr).mp hr₁).le
  have hr₂r : r₂ ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr).mp hr₂).le
  let B₁' := B₁.monoRadius hr₁r
  let B₂' := B₂.monoRadius hr₂r
  set δ : ℝ := 3 * r ^ 2 with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hsqrt : Real.sqrt ((H : ℝ) * δ) = Real.sqrt (3 * (H : ℝ)) * r := by
    rw [hδdef, show (H : ℝ) * (3 * r ^ 2) = 3 * (H : ℝ) * r ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  set R : ℝ := 3 * r + 2 * Real.sqrt ((H : ℝ) * δ) + 2 * Real.sqrt ((H : ℝ) * δ) with hRdef
  have hRK : R = K * r := by rw [hRdef, hsqrt, hKdef]; ring
  have hR3 : 3 * r ≤ R := by
    have := Real.sqrt_nonneg ((H : ℝ) * δ)
    linarith
  have hsep : ∀ s ∈ J ∩ Icc a b, s ∈ Ioo (t - δ) (t + δ) → s = t := by
    intro s hs hsδ
    exact absurd hs.1 (hball ⟨by linarith [hsδ.1, hrδ, hδdef], by linarith [hsδ.2, hrδ, hδdef]⟩)
  have hmid : ∀ a' b' : ℝ,
      a' ∈ (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).commonTimes (some n) none →
      b' ∈ (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).commonTimes (some n) none →
      a' + δ ≤ b' → ∃ c ∈ Ioo (b' - δ) b', c ∈ A ∩ Icc a b ∧ c ∉ B₁'.exceptional ∧
        c ∉ B₂'.exceptional := by
    intro a' b' ha' hb' hab'
    have ha'I : a' ∈ Icc a b := ha'.1.2.2
    have hb'I : b' ∈ Icc a b := hb'.1.2.2
    refine MeasureTheory.exists_mem_Ioo_of_volume_lt (K := Icc a b) (fun c hc => ⟨?_, ?_⟩) hKW ?_
    · linarith [hc.1, ha'I.1]
    · linarith [hc.2, hb'I.2]
    · calc volume B₁'.exceptional + volume B₂'.exceptional
          ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal (r ^ 2) :=
            add_le_add B₁'.volume_le B₂'.volume_le
        _ = ENNReal.ofReal (2 * r ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg r) (sq_nonneg r)]; ring_nf
        _ < ENNReal.ofReal δ :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
  have B := B₁'.insertTime B₂' (hP (some n)) (hP none) hW subset_rfl sdiff_subset hδ hsep hmid
    (by nlinarith [hR3, hr, hδdef]) le_rfl
  calc _ ≤ ENNReal.ofReal R := MetricFlow.Correspondence.fDistanceWithin_le_of_comparison B
    _ ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal (hRK ▸ hrK)
    _ ≤ ε := hε'.le

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ}

/-- **Time-wise convergence at every time of a finite set.** For H-concentrated pairs, if the
convergence on compact time-intervals within ONE correspondence (retaining nothing) is time-wise
at every time of a finite set `F`, it retains all of `F` simultaneously. -/
theorem ConvergesWithinOnCompacts.of_finite {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {F : Set ℝ} {H : NNReal}
    (hP : ∀ o, (P o).flow.IsHConcentrated H) (hF : F.Finite)
    (h₀ : ConvergesWithinOnCompacts P C ∅)
    (ht : ∀ t ∈ F, ConvergesWithinOnCompacts P C {t}) :
    ConvergesWithinOnCompacts P C F := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact h₀
  | @insert a s _ hs ih =>
    exact (ih fun t h => ht t (mem_insert_of_mem a h)).insert hP hs (ht a (mem_insert a s))

end Bamler.MetricFlowPair
