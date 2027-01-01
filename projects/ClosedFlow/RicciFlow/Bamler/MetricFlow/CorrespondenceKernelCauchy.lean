/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceLocalKernelControl
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import RicciFlow.MeasureTheory.GromovWassersteinOne.MappedCauchyLimit
/-! # Actual backward-kernel probability limits
Journal Claim 5.19.1: local terminal mass and within-distance control make mapped
backward kernels Cauchy. Complete ambients yield actual weak and transport limits.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
variable (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
  (s t : A) (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n)
  (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
  (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
    C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε)
  {ρ : ProbabilityMeasure (C.Space t)}
  (hρ : Tendsto (fun n => ((μ n).probability ⟨t, C.subset_domain n (ht n)⟩).map
    (C.embedding n ⟨t, ht n⟩)) atTop (𝓝 ρ))
  {x : C.Space t} (hx : x ∈ (ρ : Measure (C.Space t)).support)
  (xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩)
  (hxn : Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 x))

include hsJ htJ hc hρ hx hxn

/-- If terminal mapped probabilities converge weakly and actual terminal points
approach a supported limit point, within-correspondence Cauchy control retaining
both times makes their mapped backward kernels transport-Cauchy. -/
theorem kernelTransportCost_cauchy_of_supported_point_limit :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.kernelTransportCost i j ⟨s, hs i, hs j⟩ ⟨t, ht i, ht j⟩ hst (xn i, xn j) < ε := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
  let r : ℝ := η / 4
  have hr : 0 < r := div_pos hηR (by norm_num)
  obtain ⟨c, hcpos, hmass⟩ := exists_pos_eventually_le_measure_ball_of_tendsto hρ hx hxn hr
  obtain ⟨NM, hNM⟩ := eventually_atTop.mp hmass
  obtain ⟨ND, hND⟩ := hc ((c / 2) * r) (mul_pos (half_pos hcpos) hr)
  obtain ⟨NP, hNP⟩ := Metric.cauchySeq_iff.mp hxn.cauchySeq r hr
  refine ⟨max NM (max ND NP), fun i hi j hj => ?_⟩
  have hiM : NM ≤ i := (le_max_left _ _).trans hi
  have hiD : ND ≤ i := (le_max_left ND NP).trans ((le_max_right _ _).trans hi)
  have hjD : ND ≤ j := (le_max_left ND NP).trans ((le_max_right _ _).trans hj)
  have hiP : NP ≤ i := (le_max_right ND NP).trans ((le_max_right _ _).trans hi)
  have hjP : NP ≤ j := (le_max_right ND NP).trans ((le_max_right _ _).trans hj)
  have hball :
      (((μ i).probability ⟨t, C.subset_domain i (ht i)⟩).map
        (C.embedding i ⟨t, ht i⟩) : Measure (C.Space t))
          (Metric.ball (C.embedding i ⟨t, ht i⟩ (xn i)) r) =
      ((μ i).probability ⟨t, C.subset_domain i (ht i)⟩ : Measure _)
        (Metric.ball (xn i) r) := by
    change (((μ i).probability ⟨t, C.subset_domain i (ht i)⟩ : Measure _).map
      (C.embedding i ⟨t, ht i⟩)) (Metric.ball _ r) = _
    exact (Measure.map_apply (C.measurable_embedding i ⟨t, ht i⟩)
      Metric.isOpen_ball.measurableSet).trans
        (congrArg (fun U => ((μ i).probability ⟨t, C.subset_domain i (ht i)⟩ : Measure _) U)
          ((C.isometry_embedding i ⟨t, ht i⟩).preimage_ball (xn i) r))
  have hm : ENNReal.ofReal (2 * (c / 2)) ≤
      ((μ i).probability ⟨t, C.subset_domain i (ht i)⟩ : Measure _) (Metric.ball (xn i) r) :=
    (congrArg ENNReal.ofReal (by ring : (2 : ℝ) * (c / 2) = c)).trans_le
      ((hNM i hiM).trans_eq hball)
  have hp : edist (C.embedding i ⟨t, ht i⟩ (xn i))
      (C.embedding j ⟨t, ht j⟩ (xn j)) ≤ ENNReal.ofReal r := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hNP i hiP j hjP).le
  have hcost := C.kernelTransportCost_le_four_mul_of_local_mass i j
    ⟨s, hs i, hs j⟩ ⟨t, ht i, ht j⟩ hst (μ i) (μ j) hsJ htJ (xn i, xn j)
      (half_pos hcpos) (hND i hiD j hjD) hp hm
  have he : ENNReal.ofReal (4 * r) = (η : ℝ≥0∞) := by
    have hh : 4 * r = (η : ℝ) := by dsimp [r]; ring
    rw [hh, ENNReal.ofReal_coe_nnreal]
  exact hcost.trans_lt (he.trans_lt hηε)

/-- In a complete earlier-time ambient, the actual mapped backward kernels have
a probability limit, both weakly and in transport. No ambient separability or
first-moment assumption is needed; support and reproduction are separate steps. -/
theorem exists_kernel_probability_limit_of_supported_point_limit
    [CompleteSpace (C.Space s)] :
    ∃ ν : ProbabilityMeasure (C.Space s),
      Tendsto (fun n => ((F n).kernelProbability
        ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map
          (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 ν) ∧
      Tendsto (fun n => wassersteinOnePrimal
        (((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst (xn n)).map (C.embedding n ⟨s, hs n⟩)) ν)
        atTop (𝓝 0) := by
  obtain ⟨L, e, _, _, hweak, hW⟩ :=
    MetricProbabilitySpace.exists_supported_limit_of_mapped_cauchy
      (X := fun n => (F n).Slice ⟨s, C.subset_domain n (hs n)⟩)
      (Z := C.Space s)
      (fun n => (F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
        ⟨t, C.subset_domain n (ht n)⟩ hst (xn n))
      (fun n => C.embedding n ⟨s, hs n⟩) (fun n => C.continuous_embedding n ⟨s, hs n⟩)
      (C.kernelTransportCost_cauchy_of_supported_point_limit μ s t hs ht hst hsJ htJ hc
        hρ hx xn hxn)
  exact ⟨L.probability.map e, hweak, hW⟩
end Bamler.MetricFlow.Correspondence
