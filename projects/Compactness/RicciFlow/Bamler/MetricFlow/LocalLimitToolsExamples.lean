/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness
import RicciFlow.Bamler.MetricFlow.EquiLipschitzDenseExtension
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangentLimitExample
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessExamples
import RicciFlow.Bamler.MetricFlow.StrictConvergenceTheorems
import RicciFlow.Bamler.MetricFlow.IntrinsicExamples
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
/-! # Non-vacuity of the metric-lane tools of Lemma 9.23

Every hypothesis of the four tools is met by concrete data, and each conclusion is used.

- **Claim 9.23.1 and journal Theorem 6.15(b) on compact time-intervals**: the constant sequence of
  the Euclidean pair over `(-1, 0]` with the Gaussian conjugate heat kernel of the origin at time
  `1` (journal Example 3.48) satisfies the standing assumptions `SmoothConvergence.Setting` of
  Section 9.4 (`gauss_setting`): the interval is left-open, the flows are intrinsic and
  `4n`-concentrated, and the constant sequence converges on compact time-intervals. The origin at
  time `0` converges to itself within the correspondence (`gauss_pointConvergesWithin`), and the
  conjugate heat kernels at time `-1/2` converge in `W₁` (`gauss_tendsto_wassersteinOnePrimal`),
  through `ConvergesWithinOnCompacts.eventually_wassersteinOnePrimal_le_of_onCompacts`.
- **Claim 9.23.3, first step**: the points `1/(n+1)` of `ℝ` with their point masses subconverge to
  `0`, both in the completion and in the complete carrier `{0}` of the limit measure
  (`real_completion_limit`, `real_exists_subseq_tendsto_zero`); in an ambient slice of the
  identity correspondence of the Euclidean flows, the subsequence converges to the image of a slice
  point (`gauss_exists_embedding_eq_zero`).
- **Claim 9.23.3, second step**: the `1`-Lipschitz translates `x ↦ x + 1/(n+1)` of `ℝ`, Cauchy on
  the rationals, converge to the identity uniformly on `[0, 1]`
  (`real_shift_tendstoUniformlyOn`).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace Bamler.MetricFlow.SmoothConvergence.LocalLimitToolsExamples
open MetricFlowPair MetricFlow.Correspondence MetricFlowPair.EuclideanTangentLimit

/-- The time `-1/2` is an actual time of the Euclidean pair over `(-1, 0]`. -/
theorem neg_half_mem_gaussPair_times (n : ℕ) : (-1 / 2 : ℝ) ∈ (gaussPair n (some 0)).times := by
  norm_num [gaussPair, ofConjugateHeatFlow, gaussDomain]

/-- The constant correspondence of the Euclidean pair over `(-1, 0]`. -/
abbrev gaussConstant (n : ℕ) :
    Correspondence.{0, 0} (fun _ : Option ℕ => (gaussPair n (some 0)).flow)
      (gaussPair n (some 0)).times :=
  (constant (gaussPair n (some 0)).flow Unit).reindex fun _ : Option ℕ => ()

/-- **The standing assumptions of Section 9.4 hold for a constant sequence**: the Euclidean pair
over the left-open interval `(-1, 0]` with the Gaussian conjugate heat kernel, repeated, with its
constant correspondence and the time-wise set of all its times. -/
theorem gauss_setting (n : ℕ) :
    Setting (fun _ : Option ℕ => gaussPair n (some 0)) (gaussConstant n)
      (gaussPair n (some 0)).times (4 * n) where
  ordConnected _ := ordConnected_gaussDomain (some 0)
  fullyDefined _ := subset_rfl
  almostAlwaysIntrinsic _ :=
    (euclideanFlow_isIntrinsic n (gaussDomain (some 0))).isAlmostAlwaysIntrinsic
  hConcentrated _ := gaussPair_isHConcentrated n (some 0)
  leftOpen _ t ht := by
    have ht' : t ∈ Ioc (-1 : ℝ) 0 := ht
    exact ⟨(t - 1) / 2, (show (t - 1) / 2 ∈ Ioc (-1 : ℝ) 0 from
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩), by linarith [ht'.1]⟩
  ambient := rfl
  converges := convergesWithinOnCompacts_const _
  terminal tm htm := ⟨htm.1, fun _ h => euclideanFlow_isIntrinsic n (gaussDomain (some 0)) ⟨tm, h⟩⟩

/-- **The origin at time `0` converges to itself within the constant correspondence** (journal
Definition 6.10), uniformly over all times of the pair. -/
theorem gauss_pointConvergesWithin (n : ℕ) :
    (gaussConstant n).PointConvergesWithin (fun _ => ⟨0, zero_mem_gaussPair_times n (some 0)⟩)
      (fun _ => (0 : EuclideanSpace ℝ (Fin n))) (gaussPair n (some 0)).times :=
  ((convergesWithinOnCompacts_const (gaussPair n (some 0))).pointConvergesWithin
    (ordConnected_gaussDomain (some 0)) (T := 0) (fun _ => zero_mem_gaussPair_times n (some 0))
    (zero_mem_gaussPair_times n (some 0)) (fun _ => (0 : EuclideanSpace ℝ (Fin n)))
    tendsto_const_nhds).1

/-- **Claim 9.23.1 on the constant Euclidean sequence**: the embedded conjugate heat kernels of
the origin at time `0`, evaluated at time `-1/2`, converge in the primal `W₁` distance. -/
theorem gauss_tendsto_wassersteinOnePrimal (n : ℕ) :
    Tendsto (fun k : ℕ => wassersteinOnePrimal
      (((gaussPair n (some 0)).flow.kernelProbability ⟨-1 / 2, neg_half_mem_gaussPair_times n⟩
          ⟨0, zero_mem_gaussPair_times n (some 0)⟩ (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
          (0 : EuclideanSpace ℝ (Fin n))).map
        ((gaussConstant n).embedding (some k) ⟨-1 / 2, neg_half_mem_gaussPair_times n⟩))
      (((gaussPair n (some 0)).flow.kernelProbability ⟨-1 / 2, neg_half_mem_gaussPair_times n⟩
          ⟨0, zero_mem_gaussPair_times n (some 0)⟩ (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
          (0 : EuclideanSpace ℝ (Fin n))).map
        ((gaussConstant n).embedding none ⟨-1 / 2, neg_half_mem_gaussPair_times n⟩)))
      atTop (𝓝 0) := by
  have h := (gauss_setting n).eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin
    (gauss_pointConvergesWithin n) (t₀ := -1 / 2) (neg_half_mem_gaussPair_times n)
    (neg_half_mem_gaussPair_times n) (show (-1 / 2 : ℝ) < 0 by norm_num)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => (h.2 ε hε).mono fun k hk => ?_
  exact hk ⟨neg_half_mem_gaussPair_times n, neg_half_mem_gaussPair_times n⟩
    (show (-1 / 2 : ℝ) < 0 by norm_num)

/-- The points `1/(n+1)` of `ℝ` converge to `0`. -/
theorem tendsto_one_div_add_one :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The point masses at `1/(n+1)` converge to the point mass at `0` in `W₁`. -/
theorem tendsto_wassersteinOnePrimal_dirac_one_div_add_one :
    Tendsto (fun n : ℕ => wassersteinOnePrimal
      (Measure.dirac (1 / ((n : ℝ) + 1))).toProbabilityMeasure
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure) atTop (𝓝 0) := by
  simp_rw [wassersteinOnePrimal_dirac_dirac_of_borel]
  exact tendsto_iff_edist_tendsto_0.mp tendsto_one_div_add_one

/-- Every ball around a point has full mass for the point mass at that point. -/
theorem mass_dirac_ball :
    ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
      m ≤ ((Measure.dirac (1 / ((n : ℝ) + 1))).toProbabilityMeasure : Measure ℝ)
        (ball (1 / ((n : ℝ) + 1)) r) :=
  fun _ hr _ => ⟨1, one_pos,
    Eventually.of_forall fun _ => le_of_eq (Measure.dirac_apply_of_mem (mem_ball_self hr)).symm⟩

/-- **Claim 9.23.3, first step, in the completion, on `ℝ`**: the points `1/(n+1)` with their
point masses subconverge in the completion, and the limit is forced to be `0` by the positivity of
the limit mass near it. -/
theorem real_completion_limit :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => ((1 / ((φ k : ℝ) + 1) : ℝ) : UniformSpace.Completion ℝ)) atTop
        (𝓝 ((0 : ℝ) : UniformSpace.Completion ℝ)) := by
  obtain ⟨φ, hφ, w, hlim, hsupp⟩ := exists_subseq_tendsto_completion_of_measure_ball
    (z := fun n : ℕ => 1 / ((n : ℝ) + 1)) tendsto_wassersteinOnePrimal_dirac_one_div_add_one
    one_pos mass_dirac_ball
  have hw : w = ((0 : ℝ) : UniformSpace.Completion ℝ) := by
    by_contra hne
    have hpos : 0 < dist ((0 : ℝ) : UniformSpace.Completion ℝ) w := dist_pos.mpr (Ne.symm hne)
    have h := hsupp _ hpos
    have h0 : (0 : ℝ) ∉ {y : ℝ | dist (y : UniformSpace.Completion ℝ) w <
        dist ((0 : ℝ) : UniformSpace.Completion ℝ) w} := by simp
    rw [Measure.coe_toProbabilityMeasure, Measure.dirac_apply, indicator_of_notMem h0] at h
    exact lt_irrefl 0 h
  rw [hw] at hlim
  exact ⟨φ, hφ, hlim⟩

/-- **Claim 9.23.3, first step, with a complete carrier, on `ℝ`**: the points `1/(n+1)` with
their point masses subconverge in `ℝ` to a point of the complete carrier `{0}` of the limit
measure, hence to `0`. -/
theorem real_exists_subseq_tendsto_zero :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, y, hy, hlim⟩ := exists_subseq_tendsto_of_measure_ball_of_isComplete
    (z := fun n : ℕ => 1 / ((n : ℝ) + 1)) tendsto_wassersteinOnePrimal_dirac_one_div_add_one
    one_pos mass_dirac_ball isCompact_singleton.isComplete
    (by rw [Measure.coe_toProbabilityMeasure, Measure.dirac_apply' _
      (measurableSet_singleton 0).compl]; simp)
  rw [mem_singleton_iff] at hy
  rw [hy] at hlim
  exact ⟨φ, hφ, hlim⟩

/-- The time `0` of the identity correspondence of the Euclidean flows. -/
theorem zero_mem_gaussCorrespondence_times : (0 : ℝ) ∈ (gaussCorrespondence 1).times (some 0) := by
  change (0 : ℝ) ∈ Ioc (-1 : ℝ) 0
  norm_num

/-- **Claim 9.23.3, first step, in an ambient slice of a correspondence**: in the identity
correspondence of the Euclidean flows on `ℝ¹`, points at the image of the origin, with the image
of its point mass, subconverge to the image of a slice point, which is the origin. -/
theorem gauss_exists_embedding_eq_zero :
    ∃ x : (gaussPair 1 (some 0)).flow.Slice
        ⟨0, (gaussCorrespondence 1).subset_domain (some 0) zero_mem_gaussCorrespondence_times⟩,
      (gaussCorrespondence 1).embedding (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩ x =
        (0 : EuclideanSpace ℝ (Fin 1)) := by
  let x₀ : (gaussPair 1 (some 0)).flow.Slice
      ⟨0, (gaussCorrespondence 1).subset_domain (some 0) zero_mem_gaussCorrespondence_times⟩ :=
    (0 : EuclideanSpace ℝ (Fin 1))
  have hμ : Tendsto (fun _ : ℕ => wassersteinOnePrimal
      ((Measure.dirac x₀).toProbabilityMeasure.map
        ((gaussCorrespondence 1).embedding (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩))
      ((Measure.dirac x₀).toProbabilityMeasure.map
        ((gaussCorrespondence 1).embedding (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩)))
      atTop (𝓝 0) := by
    simp only [wassersteinOnePrimal_self, tendsto_const_nhds]
  have hmass : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ _ : ℕ in atTop,
      m ≤ (((Measure.dirac x₀).toProbabilityMeasure.map
        ((gaussCorrespondence 1).embedding (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩) :
          ProbabilityMeasure _) : Measure _)
        (ball ((gaussCorrespondence 1).embedding (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩
          x₀) r) :=
    fun r hr _ => by
      have hx : x₀ ∈ (gaussCorrespondence 1).embedding (some 0)
          ⟨0, zero_mem_gaussCorrespondence_times⟩ ⁻¹' ball ((gaussCorrespondence 1).embedding
            (some 0) ⟨0, zero_mem_gaussCorrespondence_times⟩ x₀) r := mem_ball_self hr
      exact ⟨1, one_pos, Eventually.of_forall fun _ => le_of_eq
        ((map_apply' (Measure.dirac x₀).toProbabilityMeasure
          ((gaussCorrespondence 1).measurable_embedding _ _).aemeasurable measurableSet_ball).trans
          (Measure.dirac_apply_of_mem hx)).symm⟩
  obtain ⟨φ, -, x, hlim⟩ :=
    (gaussCorrespondence 1).exists_subseq_tendsto_embedding_of_measure_ball (some 0)
      ⟨0, zero_mem_gaussCorrespondence_times⟩ _ hμ one_pos hmass
  exact ⟨x, tendsto_nhds_unique hlim tendsto_const_nhds⟩

/-- **Claim 9.23.3, second step, on `ℝ`**: the `1`-Lipschitz translates `x ↦ x + 1/(n+1)`, Cauchy
on the dense set of rationals, converge to a `1`-Lipschitz limit uniformly on compact sets; the
limit is the identity, so the convergence is uniform on `[0, 1]`. -/
theorem real_shift_tendstoUniformlyOn :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x + 1 / ((n : ℝ) + 1)) id atTop (Icc 0 1) := by
  have hF : ∀ n : ℕ, LipschitzWith 1 fun x : ℝ => x + 1 / ((n : ℝ) + 1) := fun _ =>
    LipschitzWith.of_dist_le_mul fun x y =>
      le_of_eq (by rw [dist_add_right, NNReal.coe_one, one_mul])
  have hpt : ∀ x : ℝ, Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := fun x => by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add
      tendsto_one_div_add_one
    rwa [add_zero] at h
  obtain ⟨g, -, hg, hu⟩ :=
    RicciFlow.Topology.LipschitzWith.exists_tendstoUniformlyOn_of_cauchySeq_dense hF
      Rat.denseRange_cast fun x _ => (hpt x).cauchySeq
  have hgid : g = id := funext fun x => tendsto_nhds_unique (hg x) (hpt x)
  rw [← hgid]
  exact hu _ isCompact_Icc

end Bamler.MetricFlow.SmoothConvergence.LocalLimitToolsExamples
