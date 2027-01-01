/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.Structure.NashFloorConjugateComparison
import RicciFlow.MeasureTheory.MetricVariance
import RicciFlow.MeasureTheory.Integral.SecondMoment
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Tools for the `P*` capture of exact-time approximants

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285.

* `pstarCap_exists_point_lintegral_edist_le` — a point `y` with
  `∫ d(y, ·) dν ≤ Var(ν)^{1/2}` (no diameter bound).
* `pstarCap_wassersteinOnePrimal_chain` — the `W₁` triangle inequality through two isometric
  embeddings into a common ambient metric space.
* `pstarCap_conjugate_kernel_le` — `W₁(μ_s, ν_{p; s}) ≤ ∫ d(p, ·) dμ_T`.
* `pstarCap_exists_good_time` — a time of a compact interval outside two sets of small measure.
* `Setting.pstarCap_exists_pointConvergesWithin_extend_time` — `exists_pointConvergesWithin_extend`
  with approximants at the time of `z` itself when every source flow is defined there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

/-- **A point of small mean distance.** For a probability measure `ν` on a second-countable
metric space there is `y` with `∫ d(y, ·) dν ≤ Var(ν)^{1/2}`. -/
theorem pstarCap_exists_point_lintegral_edist_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (ν : ProbabilityMeasure X) :
    ∃ y : X, ∫⁻ x, edist y x ∂(ν : Measure X) ≤
      metricVariance (ν : Measure X) (ν : Measure X) ^ (1 / (2 : ℝ)) := by
  have hm : Measurable fun y : X => ∫⁻ x, edist y x ^ 2 ∂(ν : Measure X) :=
    (measurable_edist.pow_const 2).lintegral_prod_right'
  obtain ⟨y, hy⟩ := exists_le_lintegral (μ := (ν : Measure X)) hm.aemeasurable
  refine ⟨y, (lintegral_le_lintegral_sq_rpow_half (ν : Measure X)
    (measurable_edist_right.aemeasurable)).trans ?_⟩
  exact ENNReal.rpow_le_rpow hy (by norm_num)

/-- **The `W₁` chain through a common ambient space.** -/
theorem pstarCap_wassersteinOnePrimal_chain {X Y W : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [MetricSpace W] [MeasurableSpace W] [BorelSpace W] {i : X → W} {j : Y → W}
    (hi : Isometry i) (hj : Isometry j) (px pz : ProbabilityMeasure X)
    (qm qz : ProbabilityMeasure Y) :
    wassersteinOnePrimal px pz ≤ wassersteinOnePrimal (px.map i) (qm.map j) +
      wassersteinOnePrimal qm qz + wassersteinOnePrimal (pz.map i) (qz.map j) := by
  have h1 := wassersteinOnePrimal_map_triangle px qm pz hi hj hi
  have h2 := wassersteinOnePrimal_map_triangle qm qz pz hj hj hi
  rw [wassersteinOnePrimal_map_eq_of_complete_source px pz hi] at h1
  rw [wassersteinOnePrimal_map_eq_of_complete_source qm qz hj,
    wassersteinOnePrimal_comm (qz.map j)] at h2
  calc wassersteinOnePrimal px pz
      ≤ wassersteinOnePrimal (px.map i) (qm.map j) + wassersteinOnePrimal (qm.map j) (pz.map i) :=
        h1
    _ ≤ wassersteinOnePrimal (px.map i) (qm.map j) +
        (wassersteinOnePrimal qm qz + wassersteinOnePrimal (pz.map i) (qz.map j)) := by gcongr
    _ = _ := by rw [add_assoc]

/-- **A conjugate heat flow and a kernel**: `W₁(μ_s, ν_{p; s}) ≤ ∫ d(p, ·) dμ_T`. -/
theorem pstarCap_conjugate_kernel_le {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s T : I) (hsT : s ≤ T) (p : F.Slice T) :
    wassersteinOnePrimal (μ.probability s) (F.kernelProbability s T hsT p) ≤
      ∫⁻ x, edist p x ∂(μ.probability T : Measure (F.Slice T)) := by
  have h := conjugate_kernel_wassersteinOnePrimal_mono F μ s T T hsT le_rfl p
  rw [kernelProbability_self] at h
  refine h.trans (le_of_eq ?_)
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]

/-- **A good time**: a compact interval is not covered by two sets of measure below half its
length. -/
theorem pstarCap_exists_good_time {b₁ b₂ : ℝ} (h : b₁ < b₂) (E E' : Set ℝ)
    (hE : volume E < ENNReal.ofReal ((b₂ - b₁) / 2))
    (hE' : volume E' < ENNReal.ofReal ((b₂ - b₁) / 2)) :
    ∃ t ∈ Icc b₁ b₂, t ∉ E ∧ t ∉ E' := by
  by_contra hc
  have hsub : Icc b₁ b₂ ⊆ E ∪ E' := fun t ht => by
    by_cases h1 : t ∈ E
    · exact Or.inl h1
    · by_cases h2 : t ∈ E'
      · exact Or.inr h2
      · exact absurd ⟨t, ht, h1, h2⟩ hc
  have h3 := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans (measure_union_le E E')
  rw [Real.volume_Icc] at h3
  have h2 := ENNReal.add_lt_add hE hE'
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at h2
  exact lt_irrefl _ (h3.trans_lt h2)

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Exact-time approximants** (journal Theorem 6.19, as in
`Setting.exists_pointConvergesWithin_extend`): if every source flow is defined at the time of
`z`, there are points `x n` at that very time converging to `z` within the correspondence. -/
theorem Setting.pstarCap_exists_pointConvergesWithin_extend_time {H : ℝ≥0}
    (hS : Setting P C J H) (z : (P none).flow.SpaceTime)
    (hall : ∀ n : ℕ, ((z.time : ℝ)) ∈ (P (some n)).times) :
    ∃ x : ∀ n : ℕ, (P (some n)).flow.SpaceTime, (∀ n, ((x n).time : ℝ) = z.time) ∧
      C.PointConvergesWithin (fun o => (extend z x o).time) (fun o => (extend z x o).point) J := by
  classical
  let t : Option ℕ → ℝ := fun _ => (z.time : ℝ)
  have ht : ∀ o, t o ∈ (P o).times := fun o => by
    cases o with
    | none => exact z.time.2
    | some n => exact hall n
  have htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)) := tendsto_const_nhds
  obtain ⟨xs, hxs, hpt⟩ := hS.converges.exists_pointConvergesWithin t ht (hS.ordConnected none)
    hS.hConcentrated htlim z.point
  refine ⟨fun n => ⟨⟨t (some n), ht (some n)⟩, xs (some n)⟩, fun n => rfl, ?_⟩
  have hfam : (fun o => extend z (fun n => ⟨⟨t (some n), ht (some n)⟩, xs (some n)⟩) o) =
      fun o => (⟨⟨t o, ht o⟩, xs o⟩ : (P o).flow.SpaceTime) := by
    funext o
    cases o with
    | none =>
      change z = ⟨⟨t none, ht none⟩, xs none⟩
      rw [hxs]
    | some n => rfl
  exact (pointConvergesWithin_congr hfam J).mpr hpt

end RicciFlow.Bamler.Structure
