/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeMassLimit
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeJacobian
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeMass

/-! # The actual native blowup loses no upper probability bound -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Every fixed rescaled coordinate ball is admitted by the actual chart
at late scales. There is no statement about its total off-patch extension. -/
theorem eventually_regularNativeCoordinate_closedBall_admitted
    (φ : F.RegularChart) (p : φ.Carrier) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop,
      Metric.closedBall (regularNativeCoordinateCenter φ p) (r n * R) ⊆
        (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
          (extChartAt (𝓡 φ.dim) p).target := by
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let U : Set φ.Coord := e.symm ⁻¹' (extChartAt (𝓡 φ.dim) p).target
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage e.symm.continuous
  have hp : regularNativeCoordinateCenter φ p ∈ U := by
    change e.symm (e ((extChartAt (𝓡 φ.dim) p) p)) ∈ (extChartAt (𝓡 φ.dim) p).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target p
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hh : ∀ᶠ n in atTop, r n * R < ε := by
    have ht : Tendsto (fun n => r n * R) atTop (𝓝 0) := by simpa using hr.mul_const R
    exact ht.eventually (Iio_mem_nhds hε)
  filter_upwards [hh] with n hn
  intro y hy
  exact hball ((Metric.mem_closedBall.mp hy).trans_lt hn)

/-- The genuine local probability inequality and the true physical
Jacobian imply that every positive-age row of the smooth blowup is a
subprobability. No prelimit global chart-density mass assumption remains. -/
theorem RegularNativeKernelBlowupLimit.lintegral_weighted_le_one
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ x : φ.Coord, ENNReal.ofReal (B.kernelLimit σ x *
      Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det)) ≤ 1 := by
  let dens : ℕ → φ.Coord → ℝ≥0∞ := fun n x => ENNReal.ofReal
    (regularNativeKernelBlowup φ p t (r n) σ x *
      chartDensityOnE (φ.metric ((t : ℝ) - (r n : ℝ)^2 * σ)) p
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
          (regularNativeCoordinateCenter φ p + (r n : ℝ) • x)))
  have htimes : φ.times ∈ 𝓝 (t : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhds hct htd)
    intro s hs
    exact φ.ordConnected_times.out hc hd ⟨hs.1.le,hs.2.le⟩
  have ht : (t : ℝ) ∈ φ.openTimes := ⟨t.2,mem_nhdsWithin_of_mem_nhds htimes⟩
  have htI : I ∈ 𝓝 (t : ℝ) := mem_of_superset htimes φ.times_subset
  have hclock : ∀ᶠ n in atTop, (t : ℝ) - (r n : ℝ)^2 * σ ∈ Ioo c d := by
    have hcvg : Tendsto (fun n => (t : ℝ) - (r n : ℝ)^2 * σ) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.sub ((hlim.pow 2).mul_const σ)
    exact hcvg.eventually (Ioo_mem_nhds hct htd)
  have hlocal (R : ℕ) : ∀ᶠ n in atTop,
      AEMeasurable (dens n) (volume.restrict (Metric.ball (0 : φ.Coord) (R : ℝ))) ∧
        (∫⁻ x in Metric.ball (0 : φ.Coord) (R : ℝ), dens n x) ≤ 1 := by
    have ha : 0 < σ / 2 := by positivity
    have hab : σ / 2 < σ + 1 := by linarith
    have hσab : σ ∈ Icc (σ / 2) (σ + 1) := ⟨by linarith,by linarith⟩
    let K : Set (ℝ × φ.Coord) := Icc (σ / 2) (σ + 1) ×ˢ
      Metric.closedBall 0 ((R : ℝ) + 1)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    filter_upwards [eventually_regularNativeKernelBlowup_smooth_on_cylinder
      hI hIl φ p t ht htI r hr hlim (a := σ / 2) (b := σ + 1)
        (R := (R : ℝ) + 1) ha hab,
      eventually_regularNativeDensity_scaled_smooth_on_compact φ p t hc hd hct htd
        (fun n => (r n : ℝ)) hlim K hK,
      eventually_regularNativeCoordinate_closedBall_admitted φ p (fun n => (r n : ℝ)) hlim R,
      hclock] with n hkn hjn hadmit htime
    have hmap : MapsTo (fun x : φ.Coord => (σ,x)) (Metric.ball 0 (R : ℝ))
        (Icc (σ / 2) (σ + 1) ×ˢ Metric.ball 0 ((R : ℝ) + 1)) := by
      intro x hx
      exact ⟨hσab,Metric.ball_subset_ball (by linarith) hx⟩
    have hmapJ : MapsTo (fun x : φ.Coord => (σ,x)) (Metric.ball 0 (R : ℝ)) K :=
      fun x hx => ⟨hσab,Metric.ball_subset_closedBall (hmap hx).2⟩
    have hslice : Continuous (fun x : φ.Coord => (σ,x)) := by fun_prop
    have hk : ContinuousOn (regularNativeKernelBlowup φ p t (r n) σ)
        (Metric.ball 0 (R : ℝ)) := by
      simpa only [Function.comp_def,Function.uncurry] using
        hkn.continuousOn.comp hslice.continuousOn hmap
    have hj : ContinuousOn (fun x : φ.Coord =>
        chartDensityOnE (φ.metric ((t : ℝ) - (r n : ℝ)^2 * σ)) p
          ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
            (regularNativeCoordinateCenter φ p + (r n : ℝ) • x)))
        (Metric.ball 0 (R : ℝ)) := by
      simpa only [Function.comp_def] using hjn.continuousOn.comp hslice.continuousOn hmapJ
    have hτ : (t : ℝ) - (r n : ℝ)^2 * σ ∈ φ.openTimes := by
      refine ⟨φ.ordConnected_times.out hc hd ⟨htime.1.le,htime.2.le⟩,?_⟩
      apply mem_nhdsWithin_of_mem_nhds
      apply mem_of_superset (Ioo_mem_nhds htime.1 htime.2)
      intro s hs
      exact φ.ordConnected_times.out hc hd ⟨hs.1.le,hs.2.le⟩
    have hbefore : (t : ℝ) - (r n : ℝ)^2 * σ < (t : ℝ) := by
      have hrn : (0 : ℝ) < r n := by exact_mod_cast hr n
      have hh : 0 < (r n : ℝ)^2 * σ := by positivity
      linarith
    refine ⟨?_,?_⟩
    · exact (ENNReal.continuous_ofReal.comp_continuousOn (hk.mul hj)).aemeasurable
        Metric.isOpen_ball.measurableSet
    · simpa only [dens] using regularNativeKernelBlowup_local_weighted_mass_le_one
        hI hIl φ p t (r n) (hr n) (σ := σ) (R := R) hτ hbefore hadmit
  apply lintegral_limit_le_one_of_eventual_local_subprobability_densities
    (volume : Measure φ.Coord) 0 (fun n => dens (B.subsequence n))
  · intro R
    exact B.strictMono.tendsto_atTop.eventually (hlocal R)
  · intro x
    exact B.weighted_density_tendsto hc hd hct htd hlim hσ x

end RicciFlow.VolumeDichotomy.Closing
