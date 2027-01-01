/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSolitonDiracMomentScaling
import RicciFlow.Bamler.MetricFlow.KernelComparison
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient

/-! # Natural convergence of the physical soliton realization

Compare backward kernels at the earlier of the two pole times, then contract to
any prescribed strict-past slice. Only the limiting spatial trajectory needs a
time-drift bound. The varying spatial points enter through same-time contraction.
-/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
  {μ : F.ConjugateHeatFlow} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A : SolitonModel hI F μ X)

/-- Time drift at a fixed model point and the spatial distance on the moving slice
bound the transport distance on every common strict-past or equal-time slice. -/
theorem soliton_model_common_past_cost_of_point_drift (x : X) (D : ℝ)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-2) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) →
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal (D * Real.sqrt ((t : ℝ) - s)))
    (b t u : I) (bt : b ≤ t) (bu : b ≤ u) (ht : (t : ℝ) ∈ Icc (-2) (-1))
    (hu : (u : ℝ) ∈ Icc (-2) (-1)) (y : X) :
    wassersteinOnePrimal (F.kernelProbability b u bu (A.phiInv u y))
      (F.kernelProbability b t bt (A.phiInv t x)) ≤
        ENNReal.ofReal (2 * dist y x) + ENNReal.ofReal (D * Real.sqrt |(u : ℝ) - t|) := by
  have duration (s v : I) (sv : s ≤ v) (bs : b ≤ s)
      (hs : (s : ℝ) ∈ Icc (-2) (-1)) (hv : (v : ℝ) ∈ Icc (-2) (-1)) :
      wassersteinOnePrimal (F.kernelProbability b s bs (A.phiInv s x))
        (F.kernelProbability b v (bs.trans sv) (A.phiInv v x)) ≤
          ENNReal.ofReal (D * Real.sqrt ((v : ℝ) - s)) := by
    apply (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b s s v bs le_rfl sv _ _).trans
    rw [F.kernelProbability_self,wassersteinOnePrimal_dirac]
    exact drift s v sv hs hv
  apply (wassersteinOnePrimal_triangle _ (F.kernelProbability b u bu (A.phiInv u x)) _).trans
  apply add_le_add
  · apply (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b u u u bu le_rfl le_rfl _ _).trans
    rw [F.kernelProbability_self,F.kernelProbability_self,wassersteinOnePrimal_dirac_dirac_of_borel,
      edist_dist,A.dist_eq,A.phi_phiInv,A.phi_phiInv]
    have scale : solitonScale (u : ℝ) ≤ 2 := by
      apply NNReal.sqrt_le_iff_le_sq.mpr
      apply Real.toNNReal_le_iff_le_coe.mpr
      norm_num only [NNReal.coe_pow,NNReal.coe_ofNat]
      linarith only [hu.1]
    exact ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast scale) dist_nonneg)
  · rcases le_total u t with le | le
    · rw [abs_of_nonpos (sub_nonpos.mpr (show (u : ℝ) ≤ t from le)), neg_sub]
      exact duration u t le bu hu ht
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ u from le)), wassersteinOnePrimal_comm]
      exact duration t u le bt ht hu

/-- Product convergence of the physical times and model points gives convergence
in the metric flow's natural spacetime topology at an interior time of the band. -/
theorem soliton_model_realization_tendsto_of_point_drift {α : Type*} (l : Filter α)
    (u : α → I) (y : α → X) (t : I) (x : X) (left : IsLeftAccumulationTime I t)
    (band : (t : ℝ) ∈ Ioo (-2) (-1))
    (time : Tendsto (fun i => (u i : ℝ)) l (𝓝 (t : ℝ))) (space : Tendsto y l (𝓝 x))
    (D : ℝ) (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-2) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) →
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal (D * Real.sqrt ((t : ℝ) - s))) :
    Tendsto (fun i => (⟨u i,A.phiInv (u i) (y i)⟩ : F.SpaceTime)) l
      (𝓝 (⟨t,A.phiInv t x⟩ : F.SpaceTime)) := by
  apply F.tendsto_of_time_of_hasPastKernelLimit _ l _ left time
  intro b hb ε hε
  have hs : Tendsto (fun i => 2 * dist (y i) x) l (𝓝 0) := by
    simpa using (space.dist (tendsto_const_nhds (x := x))).const_mul (2 : ℝ)
  have ht : Tendsto (fun i => D * Real.sqrt |(u i : ℝ) - t|) l (𝓝 0) := by
    have root := Real.continuous_sqrt.continuousAt.tendsto.comp (time.sub_const (t : ℝ)).abs
    simpa using root.const_mul D
  have cost : Tendsto (fun i => ENNReal.ofReal (2 * dist (y i) x) +
      ENNReal.ofReal (D * Real.sqrt |(u i : ℝ) - t|)) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,add_zero] using
      (ENNReal.tendsto_ofReal hs).add (ENNReal.tendsto_ofReal ht)
  filter_upwards [time.eventually (Ioi_mem_nhds (show (b : ℝ) < t from hb)),
    time.eventually (isOpen_Ioo.mem_nhds band),
    cost.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε))]
    with i earlier inside small
  refine ⟨earlier.le,?_⟩
  exact (soliton_model_common_past_cost_of_point_drift A x D drift b t (u i) hb.le earlier.le
    (Ioo_subset_Icc_self band) (Ioo_subset_Icc_self inside) (y i)).trans_lt small

end RicciFlow.VolumeDichotomy
