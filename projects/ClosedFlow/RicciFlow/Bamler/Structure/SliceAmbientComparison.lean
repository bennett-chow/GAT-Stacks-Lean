/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.MetricSpace.Gluing
import RicciFlow.Bamler.Structure.RowShiftContinuityChildren
import RicciFlow.Bamler.Structure.RowShiftKernelSameFlowGeneric
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.Measure.ProbabilityMap

/-! # Child (B1) of the row-shift split: comparison through almost isometries

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_slight_timeshift` (l.7379 and
l.7385–7387). We prove `SliceAmbientComparisonStatement`: at every time glue the two ambient
slices along the almost isometry `f_τ` with gap `ε / 2` (Mathlib `Metric.glueMetricApprox`),
then run the argument of `fDistanceOn_le_of_slice_embeddings` with an additive kernel error.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

namespace SliceAmbientComparison

/-- **Approximate gluing along an almost isometry.** If `f : A → B` distorts distances by at
most `ε > 0` and `A` is nonempty, then `A` and `B` embed isometrically into one metric space
`Z` so that `a` and `f a` land at distance `ε / 2` (Mathlib `Metric.glueMetricApprox` on
`A ⊕ B` with `Φ = id`, `Ψ = f`). -/
theorem exists_glue {A B : Type} [MetricSpace A] [MetricSpace B] [Nonempty A] (f : A → B)
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ x y : A, |dist (f x) (f y) - dist x y| ≤ ε) :
    ∃ (Z : Type) (_ : MetricSpace Z) (i : A → Z) (j : B → Z),
      Isometry i ∧ Isometry j ∧ ∀ a, dist (i a) (j (f a)) = ε / 2 := by
  have H : ∀ p q : A, |dist (id p) (id q) - dist (f p) (f q)| ≤ 2 * (ε / 2) := fun p q => by
    rw [abs_sub_comm, show 2 * (ε / 2) = ε by ring]
    exact hf p q
  let : MetricSpace (A ⊕ B) := Metric.glueMetricApprox id f (ε / 2) (by positivity) H
  exact ⟨A ⊕ B, inferInstance, Sum.inl, Sum.inr, Isometry.of_dist_eq fun _ _ => rfl,
    Isometry.of_dist_eq fun _ _ => rfl,
    fun a => Metric.glueDist_glued_points id f (ε / 2) a⟩

/-- **Transport through a glued ambient.** Let `X`, `Y` embed isometrically into `A`, `B`,
let `f : A → B` be measurable, and let `i : A → Z`, `j : B → Z` be isometries with
`dist (i a) (j (f a)) = δ`. Then the `W₁` distance in `Z` of the images of `μ` and `ν` is at
most their `W₁` distance read in `B` through `f`, plus `δ`: the diagonal coupling moves
`i_* μ` to `(j ∘ f)_* μ` at cost `δ`, and `j` preserves transport distance. -/
theorem wassersteinOnePrimal_glue_le {X Y A B Z : Type}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompleteSpace B] [TopologicalSpace.SeparableSpace B]
    [MeasurableSpace B] [BorelSpace B]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {ιX : X → A} {ιY : Y → B}
    (hX : Isometry ιX) (hY : Isometry ιY) {f : A → B} (hf : Measurable f) {i : A → Z}
    {j : B → Z} (hi : Isometry i) (hj : Isometry j) {δ : ℝ}
    (hij : ∀ a, dist (i a) (j (f a)) = δ) :
    wassersteinOnePrimal (μ.map (fun x => i (ιX x))) (ν.map (fun y => j (ιY y))) ≤
      wassersteinOnePrimal ((μ.map ιX).map f) (ν.map ιY) + ENNReal.ofReal δ := by
  have _ := UniformSpace.secondCountable_of_separable B
  have _ := UniformSpace.secondCountable_of_separable X
  have hιX : Measurable ιX := hX.continuous.measurable
  have hιY : Measurable ιY := hY.continuous.measurable
  have hjm : Measurable j := hj.continuous.measurable
  have him : Measurable i := hi.continuous.measurable
  have hXi : Isometry (fun x => i (ιX x)) := hi.comp hX
  have hYj : Isometry (fun y => j (ιY y)) := hj.comp hY
  have htri := wassersteinOnePrimal_map_triangle μ ((μ.map ιX).map f) ν hXi hj hYj
  have h2 : wassersteinOnePrimal (((μ.map ιX).map f).map j) (ν.map (fun y => j (ιY y))) =
      wassersteinOnePrimal ((μ.map ιX).map f) (ν.map ιY) := by
    rw [show (fun y => j (ιY y)) = j ∘ ιY from rfl, ← ProbabilityMeasure.map_map ν hjm hιY]
    exact wassersteinOnePrimal_map_eq_of_complete_source _ _ hj
  have h1 : wassersteinOnePrimal (μ.map (fun x => i (ιX x))) (((μ.map ιX).map f).map j) ≤
      ENNReal.ofReal δ := by
    have hg : Measurable (fun x => i (ιX x)) := him.comp hιX
    have hh : Measurable (fun x => j (f (ιX x))) := hjm.comp (hf.comp hιX)
    have hmap : ((μ.map ιX).map f).map j = μ.map (fun x => j (f (ιX x))) := by
      rw [ProbabilityMeasure.map_map _ hf hιX, ProbabilityMeasure.map_map _ hjm (hf.comp hιX)]
      rfl
    rw [hmap]
    have hc : ((μ : Measure X).map (fun x => (i (ιX x), j (f (ιX x))))).IsCoupling
        (μ.map (fun x => i (ιX x)) : Measure Z) (μ.map (fun x => j (f (ιX x))) : Measure Z) :=
      ⟨Measure.fst_map_prodMk hg hh, Measure.snd_map_prodMk hg hh⟩
    calc _ ≤ ∫⁻ p, edist p.1 p.2 ∂(μ : Measure X).map (fun x => (i (ιX x), j (f (ιX x)))) :=
          wassersteinOnePrimal_le_cost _ _ hc
      _ ≤ ∫⁻ x, edist (i (ιX x)) (j (f (ιX x))) ∂(μ : Measure X) :=
          lintegral_map_le _ (hg.prodMk hh).aemeasurable
      _ = ∫⁻ _, ENNReal.ofReal δ ∂(μ : Measure X) :=
          lintegral_congr fun x => by rw [edist_dist, hij]
      _ = ENNReal.ofReal δ := by simp
  calc _ ≤ _ := htri
    _ ≤ ENNReal.ofReal δ + wassersteinOnePrimal ((μ.map ιX).map f) (ν.map ιY) := by
        rw [h2]; gcongr
    _ = _ := add_comm _ _

end SliceAmbientComparison

open SliceAmbientComparison

/-- **Child (B1) holds**: comparison through slice-wise almost isometries gives
`d_𝔽(P, Q) ≤ e + c + 2ε` over `W` (journal Lemma 5.14 with errors; Bamler III,
`Lem_slight_timeshift`, l.7385–7387). -/
theorem sliceAmbientComparison : SliceAmbientComparisonStatement := by
  intro K₁ K₂ W P Q h₁ h₂ A B _ _ _ _ _ _ _ _ _ _ ιP ιQ hιP hιQ f hf ε hε hfd c e hker hprob
  have hne : ∀ τ : W, Nonempty (A τ) := fun τ =>
    have := nonempty_of_isProbabilityMeasure (P.conjugate.probability ⟨τ, h₁ τ.2⟩).toMeasure
    ⟨ιP τ (Classical.arbitrary _)⟩
  choose Z mZ i j hi hj hij using fun τ : W => @exists_glue (A τ) (B τ) _ _ (hne τ) (f τ) ε hε
    (hfd τ)
  let : ∀ τ, MeasurableSpace (Z τ) := fun τ => borel (Z τ)
  have : ∀ τ, BorelSpace (Z τ) := fun _ => ⟨rfl⟩
  let eP : ∀ τ : W, P.flow.Slice ⟨τ, h₁ τ.2⟩ → Z τ := fun τ x => i τ (ιP τ x)
  let eQ : ∀ τ : W, Q.flow.Slice ⟨τ, h₂ τ.2⟩ → Z τ := fun τ z => j τ (ιQ τ z)
  have hP : ∀ τ, Isometry (eP τ) := fun τ => (hi τ).comp (hιP τ)
  have hQ : ∀ τ, Isometry (eQ τ) := fun τ => (hj τ).comp (hιQ τ)
  -- the read-in-`B` distance is at most the glued distance plus `ε / 2`
  have hread : ∀ (τ : W) (x : P.flow.Slice ⟨τ, h₁ τ.2⟩) (z : Q.flow.Slice ⟨τ, h₂ τ.2⟩),
      edist (f τ (ιP τ x)) (ιQ τ z) ≤ edist (eP τ x) (eQ τ z) + ENNReal.ofReal (ε / 2) := by
    intro τ x z
    rw [← (hj τ).edist_eq]
    calc _ ≤ edist (j τ (f τ (ιP τ x))) (i τ (ιP τ x)) + edist (eP τ x) (eQ τ z) :=
          edist_triangle _ _ _
      _ = _ := by rw [edist_comm, edist_dist, hij, add_comm]
  have hhalf : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hker' : ∀ (s τ : W) (hst : s ≤ τ) (x : P.flow.Slice ⟨τ, h₁ τ.2⟩)
      (z : Q.flow.Slice ⟨τ, h₂ τ.2⟩),
      wassersteinOnePrimal
          ((P.flow.kernelProbability ⟨s, h₁ s.2⟩ ⟨τ, h₁ τ.2⟩ hst x).map (eP s))
          ((Q.flow.kernelProbability ⟨s, h₂ s.2⟩ ⟨τ, h₂ τ.2⟩ hst z).map (eQ s)) ≤
        edist (eP τ x) (eQ τ z) + (c + ENNReal.ofReal ε) := by
    intro s τ hst x z
    calc _ ≤ _ + ENNReal.ofReal (ε / 2) := wassersteinOnePrimal_glue_le _ _ (hιP s) (hιQ s)
          (hf s) (hi s) (hj s) (hij s)
      _ ≤ edist (f τ (ιP τ x)) (ιQ τ z) + c + ENNReal.ofReal (ε / 2) := by
          gcongr; exact hker s τ hst x z
      _ ≤ edist (eP τ x) (eQ τ z) + ENNReal.ofReal (ε / 2) + c + ENNReal.ofReal (ε / 2) := by
          gcongr; exact hread τ x z
      _ = edist (eP τ x) (eQ τ z) + (c + ENNReal.ofReal ε) := by
          rw [← hhalf]; ring
  have hprob' : ∀ τ : W, wassersteinOnePrimal
      ((P.conjugate.probability ⟨τ, h₁ τ.2⟩).map (eP τ))
      ((Q.conjugate.probability ⟨τ, h₂ τ.2⟩).map (eQ τ)) ≤ e + ENNReal.ofReal (ε / 2) :=
    fun τ => (wassersteinOnePrimal_glue_le _ _ (hιP τ) (hιQ τ) (hf τ) (hi τ) (hj τ)
      (hij τ)).trans (by gcongr; exact hprob τ)
  have htot : e + ENNReal.ofReal (ε / 2) + (c + ENNReal.ofReal ε) ≤
      e + c + ENNReal.ofReal (2 * ε) := by
    calc _ = e + c + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal ε) := by ring
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) hε.le]
        gcongr
        linarith
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ hT => ?_
  set T := e + c + ENNReal.ofReal (2 * ε) with hT_def
  set r : ℝ := T.toReal + δ with hr_def
  have hr : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by exact_mod_cast hδ)
  have hre : T + δ = ENNReal.ofReal r := by
    rw [hr_def, ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg,
      ENNReal.ofReal_toReal hT.ne, ENNReal.ofReal_coe_nnreal]
  have hTr : T ≤ ENNReal.ofReal r := hre ▸ le_self_add
  let C : Correspondence.{0, 0} (boolFlows P.flow Q.flow) W :=
    { Space := Z
      metric := mZ
      times := fun _ => W
      subset_domain := fun b => by cases b; exacts [h₁, h₂]
      subset_ambient := fun _ => subset_rfl
      embedding := fun b => by cases b; exacts [eP, eQ]
      isometry_embedding := fun b => by cases b; exacts [hP, hQ] }
  choose q hq hcost using fun τ : W =>
    exists_isCoupling_lintegral_edist_eq_of_isometry
      (P.conjugate.probability ⟨τ, h₁ τ.2⟩) (Q.conjugate.probability ⟨τ, h₂ τ.2⟩) (hP τ) (hQ τ)
  have hqP : ∀ τ, IsProbabilityMeasure (q τ) := fun τ => (hq τ).isProbabilityMeasure
  let Bc : C.AdmissibleComparison false true P.conjugate Q.conjugate ∅ r :=
    { positive := hr
      exceptional := ∅
      measurable_exceptional := nullMeasurableSet_empty
      exceptional_subset := empty_subset _
      retained := empty_subset _
      defined := fun τ hτ => ⟨hτ.1, hτ.1⟩
      coupling := fun τ => q ⟨τ, τ.2.1⟩
      isCoupling := fun τ => hq ⟨τ, τ.2.1⟩
      volume_le := by simp
      kernel_cost_le := fun s τ hst =>
        calc _ ≤ ∫⁻ p, edist (eP ⟨τ, τ.2.1⟩ p.1) (eQ ⟨τ, τ.2.1⟩ p.2) + (c + ENNReal.ofReal ε)
              ∂(q ⟨τ, τ.2.1⟩) :=
              lintegral_mono fun p => hker' ⟨s, s.2.1⟩ ⟨τ, τ.2.1⟩ hst p.1 p.2
          _ = (∫⁻ p, edist (eP ⟨τ, τ.2.1⟩ p.1) (eQ ⟨τ, τ.2.1⟩ p.2) ∂(q ⟨τ, τ.2.1⟩)) +
                (c + ENNReal.ofReal ε) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          _ = _ := by rw [hcost]
          _ ≤ e + ENNReal.ofReal (ε / 2) + (c + ENNReal.ofReal ε) := by gcongr; exact hprob' _
          _ ≤ T := htot
          _ ≤ _ := hTr }
  exact (fDistanceOn_le_of_comparison C Bc).trans_eq hre.symm

end RicciFlow.Bamler.Structure
