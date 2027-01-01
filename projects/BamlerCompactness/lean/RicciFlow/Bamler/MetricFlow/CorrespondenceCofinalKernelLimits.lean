/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelCauchy
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelLimitContraction
/-! # Independence and transport convergence along cofinal source indices -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
variable (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
  (s t : A) (i j : ℕ → ℕ) (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop)
  (hsi : ∀ n, (s : ℝ) ∈ C.times (i n)) (hti : ∀ n, (t : ℝ) ∈ C.times (i n))
  (hsj : ∀ n, (s : ℝ) ∈ C.times (j n)) (htj : ∀ n, (t : ℝ) ∈ C.times (j n))
  (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
  (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    C.fDistanceWithin m n (μ m) (μ n) J ≤ ENNReal.ofReal ε)
  {ρ : ProbabilityMeasure (C.Space t)}
  (hρ : Tendsto (fun n => ((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩).map
    (C.embedding (i n) ⟨t, hti n⟩)) atTop (𝓝 ρ))
  {x : C.Space t} (hx : x ∈ (ρ : Measure (C.Space t)).support)
  (xn : ∀ n, (F (i n)).Slice ⟨t, C.subset_domain (i n) (hti n)⟩)
  (yn : ∀ n, (F (j n)).Slice ⟨t, C.subset_domain (j n) (htj n)⟩)
  (hxn : Tendsto (fun n => C.embedding (i n) ⟨t, hti n⟩ (xn n)) atTop (𝓝 x))
  (hyn : Tendsto (fun n => C.embedding (j n) ⟨t, htj n⟩ (yn n)) atTop (𝓝 x))

include hi hj hsJ htJ hc hρ hx hxn hyn

/-- Actual backward rows at two independently cofinal source indices approach
each other in ambient transport whenever both terminal point sequences approach
the same supported terminal probability limit. No moment assumption is used. -/
theorem kernelTransportCost_tendsto_zero_of_cofinal_supported_limits :
    Tendsto (fun n => C.kernelTransportCost (i n) (j n)
      ⟨s, hsi n, hsj n⟩ ⟨t, hti n, htj n⟩ hst (xn n, yn n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
  let r : ℝ := η / 4
  have hr : 0 < r := div_pos hηR (by norm_num)
  obtain ⟨c, hcpos, hmass⟩ := exists_pos_eventually_le_measure_ball_of_tendsto hρ hx hxn hr
  obtain ⟨ND, hND⟩ := hc ((c / 2) * r) (mul_pos (half_pos hcpos) hr)
  have hp : Tendsto (fun n => dist (C.embedding (i n) ⟨t, hti n⟩ (xn n))
      (C.embedding (j n) ⟨t, htj n⟩ (yn n))) atTop (𝓝 0) := by
    simpa only [dist_self] using hxn.dist hyn
  filter_upwards [hmass, hi.eventually (eventually_ge_atTop ND),
    hj.eventually (eventually_ge_atTop ND), hp.eventually (gt_mem_nhds hr)] with n hm hni hnj hnp
  have hball :
      (((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩).map
        (C.embedding (i n) ⟨t, hti n⟩) : Measure (C.Space t))
          (Metric.ball (C.embedding (i n) ⟨t, hti n⟩ (xn n)) r) =
      ((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩ : Measure _)
        (Metric.ball (xn n) r) := by
    change (((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩ : Measure _).map
      (C.embedding (i n) ⟨t, hti n⟩)) (Metric.ball _ r) = _
    exact (Measure.map_apply (C.measurable_embedding (i n) ⟨t, hti n⟩)
      Metric.isOpen_ball.measurableSet).trans
        (congrArg (fun U =>
          ((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩ : Measure _) U)
          ((C.isometry_embedding (i n) ⟨t, hti n⟩).preimage_ball (xn n) r))
  have hmass' : ENNReal.ofReal (2 * (c / 2)) ≤
      ((μ (i n)).probability ⟨t, C.subset_domain (i n) (hti n)⟩ : Measure _)
        (Metric.ball (xn n) r) :=
    (congrArg ENNReal.ofReal (by ring : (2 : ℝ) * (c / 2) = c)).trans_le (hm.trans_eq hball)
  have hdist : edist (C.embedding (i n) ⟨t, hti n⟩ (xn n))
      (C.embedding (j n) ⟨t, htj n⟩ (yn n)) ≤ ENNReal.ofReal r := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hnp.le
  have hcost := C.kernelTransportCost_le_four_mul_of_local_mass (i n) (j n)
    ⟨s, hsi n, hsj n⟩ ⟨t, hti n, htj n⟩ hst (μ (i n)) (μ (j n)) hsJ htJ
    (xn n, yn n) (half_pos hcpos) (hND (i n) hni (j n) hnj) hdist hmass'
  have he : ENNReal.ofReal (4 * r) = (η : ℝ≥0∞) := by
    have hh : 4 * r = (η : ℝ) := by dsimp [r]; ring
    rw [hh, ENNReal.ofReal_coe_nnreal]
  exact (hcost.trans_lt (he.trans_lt hηε)).le

/-- Weak limits of actual backward rows along independently cofinal indices agree
when their terminal points converge to the same supported distinguished limit point. -/
theorem limit_kernel_independent_of_cofinal_indices
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    {ν ω : ProbabilityMeasure (C.Space s)}
    (hν : Tendsto (fun n => ((F (i n)).kernelProbability
      ⟨s, C.subset_domain (i n) (hsi n)⟩ ⟨t, C.subset_domain (i n) (hti n)⟩ hst (xn n)).map
        (C.embedding (i n) ⟨s, hsi n⟩)) atTop (𝓝 ν))
    (hω : Tendsto (fun n => ((F (j n)).kernelProbability
      ⟨s, C.subset_domain (j n) (hsj n)⟩ ⟨t, C.subset_domain (j n) (htj n)⟩ hst (yn n)).map
        (C.embedding (j n) ⟨s, hsj n⟩)) atTop (𝓝 ω)) : ν = ω := by
  apply (wassersteinOnePrimal_eq_zero_iff ν ω).mp
  apply le_antisymm _ bot_le
  have hzero := C.kernelTransportCost_tendsto_zero_of_cofinal_supported_limits μ s t i j
    hi hj hsi hti hsj htj hst hsJ htJ hc hρ hx xn yn hxn hyn
  exact (wassersteinOnePrimal_le_liminf_of_tendsto hν hω).trans_eq hzero.liminf_eq

/-- An actual backward-row transport limit along one cofinal source sequence is
also the transport limit along every other cofinal sequence with the same
supported terminal point limit. -/
theorem tendsto_kernel_rows_of_cofinal_supported_limit
    [CompleteSpace (C.Space s)] [SeparableSpace (C.Space s)]
    {ν : ProbabilityMeasure (C.Space s)}
    (hν : Tendsto (fun n => wassersteinOnePrimal
      (((F (i n)).kernelProbability ⟨s, C.subset_domain (i n) (hsi n)⟩
        ⟨t, C.subset_domain (i n) (hti n)⟩ hst (xn n)).map
          (C.embedding (i n) ⟨s, hsi n⟩)) ν) atTop (𝓝 0)) :
    Tendsto (fun n => wassersteinOnePrimal
      (((F (j n)).kernelProbability ⟨s, C.subset_domain (j n) (hsj n)⟩
        ⟨t, C.subset_domain (j n) (htj n)⟩ hst (yn n)).map
          (C.embedding (j n) ⟨s, hsj n⟩)) ν) atTop (𝓝 0) := by
  let p (n : ℕ) : ProbabilityMeasure (C.Space s) :=
    ((F (i n)).kernelProbability ⟨s, C.subset_domain (i n) (hsi n)⟩
      ⟨t, C.subset_domain (i n) (hti n)⟩ hst (xn n)).map
        (C.embedding (i n) ⟨s, hsi n⟩)
  let q (n : ℕ) : ProbabilityMeasure (C.Space s) :=
    ((F (j n)).kernelProbability ⟨s, C.subset_domain (j n) (hsj n)⟩
      ⟨t, C.subset_domain (j n) (htj n)⟩ hst (yn n)).map
        (C.embedding (j n) ⟨s, hsj n⟩)
  have hzero : Tendsto (fun n => wassersteinOnePrimal (p n) (q n)) atTop (𝓝 0) :=
    C.kernelTransportCost_tendsto_zero_of_cofinal_supported_limits μ s t i j
      hi hj hsi hti hsj htj hst hsJ htJ hc hρ hx xn yn hxn hyn
  have hsum : Tendsto (fun n => wassersteinOnePrimal (q n) (p n) +
      wassersteinOnePrimal (p n) ν) atTop (𝓝 0) := by
    have hz := hzero.congr (fun n => wassersteinOnePrimal_comm (p n) (q n))
    simpa only [add_zero] using hz.add hν
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => wassersteinOnePrimal_triangle (q n) (p n) ν)
end Bamler.MetricFlow.Correspondence
