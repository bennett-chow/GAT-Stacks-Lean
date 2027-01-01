/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CenterConvergence
import RicciFlow.Bamler.MetricFlow.KernelAmbientApproximation

/-! # Conjugate mass at a fixed pole in neighborhood slices of a metric flow

The neighborhood basis is Bamler's parabolic Wasserstein basis. The closed-ball
estimate for H-centers gives arbitrarily large mass inside these neighborhoods
as the earlier time tends to the pole time. No marked spatial identification is used. -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Topology Bamler
open scoped Topology ENNReal NNReal
namespace BryantBlueprint
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Arbitrarily large fractions of the past heat law enter any prescribed
spacetime neighborhood of the pole. The statement also applies at zero H. -/
theorem eventually_mass_in_spacetime_nhds {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (x : F.SpaceTime) (hx : MetricFlow.IsLeftAccumulationTime I x.time)
    {ι : Type*} {l : Filter ι} (s : ι → I) (hs : ∀ i, s i ≤ x.time)
    (ht : Tendsto (fun i => (s i : ℝ)) l (𝓝 (x.time : ℝ)))
    {U : Set F.SpaceTime} (hU : U ∈ 𝓝 x) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in l, 1 - (ENNReal.ofReal A)⁻¹ ≤
      F.kernel (s i) x.time (hs i) x.point {y | (⟨s i,y⟩ : F.SpaceTime) ∈ U} := by
  obtain ⟨r,hr,hbase,hsub⟩ := (F.mem_nhds_iff_exists_parabolicBall x hx U).mp hU
  let t₀ : I := ⟨(x.time : ℝ) - (r^2 : ℝ≥0),hbase⟩
  have hr' : (0 : ℝ) < r := hr
  have hbefore : (t₀ : ℝ) < x.time := sub_lt_self _ (by positivity)
  have hΔ := (tendsto_const_nhds (x := (x.time : ℝ))).sub ht
  have hH := (hΔ.const_mul (H : ℝ)).sqrt
  have hRH := ((hΔ.const_mul (H : ℝ)).const_mul A).sqrt
  have hsmall : ∀ᶠ i in l, Real.sqrt (A * ((H : ℝ) * ((x.time : ℝ) - (s i : ℝ)))) +
      Real.sqrt ((H : ℝ) * ((x.time : ℝ) - (s i : ℝ))) < r := by
    have h := hRH.add hH
    simp only [sub_self,mul_zero,Real.sqrt_zero,add_zero] at h
    exact h.eventually_lt_const hr'
  filter_upwards [ht.eventually_const_lt hbefore,hsmall] with i hi hle
  obtain ⟨z,hz⟩ := F.exists_isHCenter hF (s i) x.time (hs i) x.point
  let ρ := Real.sqrt (A * ((H : ℝ) * ((x.time : ℝ) - (s i : ℝ))))
  refine (F.one_sub_inv_le_kernel_closedBall_of_isHCenter (s i) x.time (hs i) hz hA).trans
    (measure_mono ?_)
  intro y hy
  have hdist : dist y z ≤ ρ := Metric.mem_closedBall.mp hy
  apply hsub
  refine ⟨hi.le,(show (s i : ℝ) ≤ x.time from hs i).trans
    (le_add_of_nonneg_right (by positivity)),?_⟩
  let ν := F.kernelProbability (s i) x.time (hs i) x.point
  have hcost : wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure ν < (r : ℝ≥0∞) := by
    calc _ ≤ wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
            (Measure.dirac z).toProbabilityMeasure +
            wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure ν :=
              wassersteinOnePrimal_triangle _ _ _
         _ ≤ edist y z + ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((x.time : ℝ) - s i))) := by
          rw [wassersteinOnePrimal_eq_wassersteinOne (Measure.dirac y).toProbabilityMeasure
            (Measure.dirac z).toProbabilityMeasure,wassersteinOne_dirac_dirac]
          exact add_le_add le_rfl (F.wassersteinOnePrimal_le_of_isHCenter _ _ _ hz)
         _ < _ := by
          rw [edist_dist,← ENNReal.ofReal_add dist_nonneg (Real.sqrt_nonneg _),
            ENNReal.coe_nnreal_eq]
          apply (ENNReal.ofReal_lt_ofReal_iff hr').mpr
          exact (add_le_add_left hdist _).trans_lt hle
  have hm := F.wassersteinOnePrimal_kernel_mono_of_terminal_times t₀ (s i) (s i) x.time
    hi.le le_rfl (hs i) y x.point
  rw [F.kernelProbability_self] at hm
  rw [wassersteinOnePrimal_comm]
  exact hm.trans_lt hcost

end BryantBlueprint
