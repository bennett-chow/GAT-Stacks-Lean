/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCompactMass
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeProbabilityUpper
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeConcentration
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCoordinateBalls

/-! # Actual shrinking-coordinate concentration, before passing to a limit -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The radius factor is chosen before every positive rescaled age. The
small scale threshold may depend on that age. The mass is the true physical
Jacobian times the actual rescaled moving-pole kernel on a compact patch. -/
theorem regularNativeKernelBlowup_compact_concentration
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (ht : (t : ℝ) ∈ φ.openTimes)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ : ℝ, 0 < σ → ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤
        ∫⁻ x in Metric.closedBall (0 : φ.Coord) (D * Real.sqrt σ),
          ENNReal.ofReal (regularNativeKernelBlowup φ p t (r n) σ x *
            chartDensityOnE (φ.metric ((t : ℝ) - (r n : ℝ) ^ 2 * σ)) p
              ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
                (regularNativeCoordinateCenter φ p + (r n : ℝ) • x))) := by
  let T : ℝ := t
  let tI : I := ⟨T,φ.times_subset t.2⟩
  obtain ⟨a,haT,ha,C,hC,R,hR,hcoord⟩ :=
    regular_chart_exists_uniform_coordinate_ball_bound hI hIl φ p ht
  obtain ⟨D₀,hD₀,τ₀,hτ₀,hcon⟩ :=
    regular_pole_exists_shrinking_kernel_ball_concentration hI hIl hH hai φ p tI ht hε
  refine ⟨C * D₀,mul_pos hC hD₀,?_⟩
  intro σ hσ
  let s : ℕ → ℝ := fun n => T - (r n : ℝ) ^ 2 * σ
  let ρ : ℕ → ℝ := fun n => D₀ * (r n : ℝ) * Real.sqrt σ
  have hage : Tendsto (fun n => (r n : ℝ) ^ 2 * σ) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).mul_const σ
  have hs : Tendsto s atTop (𝓝 T) := by
    simpa only [s,sub_zero] using tendsto_const_nhds.sub hage
  have hsmall : ∀ᶠ n in atTop, (r n : ℝ) ^ 2 * σ < min (T-a) τ₀ :=
    hage.eventually (Iio_mem_nhds (lt_min (sub_pos.mpr haT) hτ₀))
  have hswithin : Tendsto s atTop (𝓝[Icc a T] T) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs
    filter_upwards [hsmall] with n hn
    have hnonneg : 0 ≤ (r n : ℝ) ^ 2 * σ := mul_nonneg (sq_nonneg _) hσ.le
    exact ⟨by dsimp [s]; linarith [hn.trans_le (min_le_left _ _)],
      by dsimp [s]; linarith⟩
  have hnear := hswithin.eventually hcoord
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,mul_zero,zero_mul] using (hlim.const_mul D₀).mul_const (Real.sqrt σ)
  have hρsmall : ∀ᶠ n in atTop, ρ n ≤ R :=
    (hρ.eventually (Iio_mem_nhds hR)).mono (fun _ h => h.le)
  filter_upwards [hsmall,hnear,hρsmall,
    eventually_regularNativeCoordinate_closedBall_admitted φ p (fun n => (r n : ℝ)) hlim
      ((C * D₀) * Real.sqrt σ)] with n hn hnear hρR hadmit
  have hrn : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hρpos : 0 < ρ n := by dsimp [ρ]; positivity
  have hbefore : s n < T := by
    have hh : 0 < (r n : ℝ) ^ 2 * σ := by positivity
    dsimp [s]
    linarith
  have has : a < s n := by
    have hh := hn.trans_le (min_le_left _ _)
    dsimp [s]
    linarith
  have hsopen : s n ∈ φ.openTimes := by
    refine ⟨φ.ordConnected_times.out ha ht.1 ⟨has.le,hbefore.le⟩,?_⟩
    apply mem_nhdsWithin_of_mem_nhds
    apply mem_of_superset (Ioo_mem_nhds has hbefore)
    intro v hv
    exact φ.ordConnected_times.out ha ht.1 ⟨hv.1.le,hv.2.le⟩
  let sI : I := ⟨s n,φ.times_subset hsopen.1⟩
  have hstI : sI < tI := hbefore
  have hclose : T - τ₀ < s n := by
    have hh := hn.trans_le (min_le_right _ _)
    dsimp [s]
    linarith
  have hsqrt : Real.sqrt (T - s n) = (r n : ℝ) * Real.sqrt σ := by
    have hid : T - s n = (r n : ℝ) ^ 2 * σ := by dsimp [s]; ring
    rw [hid,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hrn]
  have hlower := hcon sI hsopen.1 hstI hclose
  rw [hsqrt] at hlower
  let x₀ := regularNativeCoordinateCenter φ p
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let A : φ.Coord → φ.Coord := fun x => x₀ + (r n : ℝ) • x
  let K : Set φ.Coord := Metric.closedBall 0 ((C * D₀) * Real.sqrt σ)
  have hAK : A '' K ⊆ e.symm ⁻¹' (extChartAt (𝓡 φ.dim) p).target := by
    rintro y ⟨x,hx,rfl⟩
    apply hadmit
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hrn.le]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hx) hrn.le
  have hmass := regularNativeKernelBlowup_compact_weighted_mass_eq
    hI hIl φ p t (r n) (hr n) σ hsopen hbefore K (isCompact_closedBall _ _) hAK
  rw [hmass]
  apply hlower.trans (measure_mono ?_)
  apply image_mono
  intro q hq
  have hqρ : q ∈ riemannianBallOf (φ.metric (s n)) p (ρ n) := by
    simpa only [ρ,mul_assoc] using hq
  obtain ⟨hqsrc,hqcoord⟩ := hnear (ρ n) hρpos hρR q hqρ
  let z : φ.Coord := (r n : ℝ)⁻¹ • (e ((extChartAt (𝓡 φ.dim) p) q) - x₀)
  have hznorm : ‖z‖ ≤ (C * D₀) * Real.sqrt σ := by
    have hncoord : ‖e ((extChartAt (𝓡 φ.dim) p) q) - x₀‖ ≤ C * ρ n := hqcoord
    calc
      ‖z‖ = (r n : ℝ)⁻¹ * ‖e ((extChartAt (𝓡 φ.dim) p) q) - x₀‖ := by
        dsimp only [z]
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrn.le)]
      _ ≤ (r n : ℝ)⁻¹ * (C * ρ n) :=
        mul_le_mul_of_nonneg_left hncoord (inv_nonneg.mpr hrn.le)
      _ = (C * D₀) * Real.sqrt σ := by dsimp [ρ]; field_simp [hrn.ne']
  have hz : z ∈ K := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hznorm
  have hAz : A z = e ((extChartAt (𝓡 φ.dim) p) q) := by
    dsimp [A,z]
    rw [smul_smul,mul_inv_cancel₀ hrn.ne',one_smul]
    abel
  refine ⟨e.symm (A z),?_,?_⟩
  · change e (e.symm (A z)) ∈ A '' K
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨z,hz,rfl⟩
  · rw [hAz,ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt (𝓡 φ.dim) p).left_inv hqsrc

end RicciFlow.VolumeDichotomy.Closing
