/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeBlowup
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaling

/-! # Actual smooth rescaled kernel fields on admitted coordinate cylinders -/
noncomputable section
open Set Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {J : Set ℝ} {F : MetricFlow.{u} J}

/-- The literal kernel blowup is jointly smooth on every cylinder whose
physical clock and spatial image lie in the original regular chart. The
field is not replaced or assumed smooth outside that chart. -/
theorem regularNativeKernelBlowup_contDiffOn_cylinder
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) (hr : 0 < r) {a b R : ℝ} (ha : 0 < a) (hab : a < b)
    (h₀ : (t : ℝ) - (r : ℝ) ^ 2 * b ∈ φ.openTimes)
    (h₂ : (t : ℝ) - (r : ℝ) ^ 2 * a ∈ φ.openTimes)
    (hball : Metric.closedBall (regularNativeCoordinateCenter φ p) ((r : ℝ) * R) ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target) :
    ContDiffOn ℝ ∞ (Function.uncurry (regularNativeKernelBlowup φ p t r))
      (Icc a b ×ˢ Metric.ball (0 : φ.Coord) R) := by
  let τ₀ : ℝ := (t : ℝ) - (r : ℝ) ^ 2 * b
  let τ₂ : ℝ := (t : ℝ) - (r : ℝ) ^ 2 * a
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h02 : τ₀ < τ₂ := by dsimp [τ₀, τ₂]; nlinarith [sq_pos_of_pos hr0]
  have hxt : τ₂ < (φ.toSpaceTime (p,t)).time := by
    change τ₂ < (t : ℝ)
    dsimp [τ₂]
    nlinarith [sq_pos_of_pos hr0]
  have hs := (reflectedKernelChart_estimateData hJ hJl φ p
    (regularNativeCoordinateCenter φ p) hball
    (a := τ₀ - 1) (b := τ₂ + 1) (by linarith) (by linarith)
    h₀ h₂ h02 (φ.toSpaceTime (p,t)) hxt).1
  let θ : ℝ × φ.Coord → ℝ × φ.Coord := fun q =>
    (-(t : ℝ) + (r : ℝ) ^ 2 * q.1,
      regularNativeCoordinateCenter φ p + (r : ℝ) • q.2)
  have hθ : ContDiff ℝ ∞ θ := by dsimp [θ]; fun_prop
  have hm : MapsTo θ (Icc a b ×ˢ Metric.ball (0 : φ.Coord) R)
      (Icc (-τ₂) (-τ₀) ×ˢ
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
          (extChartAt (𝓡 φ.dim) p).target)) := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, hball ?_⟩
    · dsimp [θ, τ₂]
      nlinarith [sq_nonneg (r : ℝ), hq.1.1]
    · dsimp [θ, τ₀]
      nlinarith [sq_nonneg (r : ℝ), hq.1.2]
    · change dist (regularNativeCoordinateCenter φ p + (r : ℝ) • q.2)
        (regularNativeCoordinateCenter φ p) ≤ (r : ℝ) * R
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg r.coe_nonneg]
      have hxnorm : ‖q.2‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hq.2
      exact mul_le_mul_of_nonneg_left hxnorm.le r.coe_nonneg
  have hh := (hs.comp hθ.contDiffOn hm).const_smul ((r : ℝ) ^ φ.dim)
  simpa only [regularNativeKernelBlowup, parabolicRescaleAt, Function.uncurry_def,
    θ, parabolicPoint_time, parabolicPoint_space, smul_eq_mul, Function.comp_def] using hh


/-- At an interior regular pole, every fixed compact coordinate cylinder
is eventually admitted and the same actual kernel blowups are smooth on
it. No global smooth coordinate representative is assumed. -/
theorem eventually_regularNativeKernelBlowup_smooth_on_cylinder
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (ht : (t : ℝ) ∈ φ.openTimes) (htI : J ∈ 𝓝 (t : ℝ)) (r : ℕ → ℝ≥0)
    (hr : ∀ n, 0 < r n)
    (hlim : Filter.Tendsto (fun n => (r n : ℝ)) Filter.atTop (𝓝 0))
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n in Filter.atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (regularNativeKernelBlowup φ p t (r n)))
        (Icc a b ×ˢ Metric.ball (0 : φ.Coord) R) := by
  let x₀ := regularNativeCoordinateCenter φ p
  let U : Set φ.Coord :=
    (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
      (extChartAt (𝓡 φ.dim) p).target
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm.continuous
  have hx : x₀ ∈ U := by
    change (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (toEuclidean ((extChartAt (𝓡 φ.dim) p) p)) ∈ (extChartAt (𝓡 φ.dim) p).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target p
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hscale : Filter.Tendsto (fun n => (r n : ℝ) * R) Filter.atTop (𝓝 0) := by
    simpa using hlim.mul_const R
  have hspace : ∀ᶠ n in Filter.atTop, (r n : ℝ) * R < δ / 2 :=
    hscale.eventually (gt_mem_nhds (half_pos hδ))
  have hto : φ.openTimes ∈ 𝓝 (t : ℝ) := by
    rw [← nhdsWithin_eq_nhds.mpr htI]
    exact φ.openTimes_mem_nhdsWithin t ht
  have htime₀ : ∀ᶠ n in Filter.atTop,
      (t : ℝ) - (r n : ℝ) ^ 2 * b ∈ φ.openTimes := by
    apply Filter.Tendsto.eventually _ hto
    simpa using tendsto_const_nhds.sub ((hlim.pow 2).mul_const b)
  have htime₂ : ∀ᶠ n in Filter.atTop,
      (t : ℝ) - (r n : ℝ) ^ 2 * a ∈ φ.openTimes := by
    apply Filter.Tendsto.eventually _ hto
    simpa using tendsto_const_nhds.sub ((hlim.pow 2).mul_const a)
  filter_upwards [hspace, htime₀, htime₂] with n hn h₀ h₂
  apply regularNativeKernelBlowup_contDiffOn_cylinder hJ hJl φ p t (r n)
    (hr n) ha hab h₀ h₂
  exact (Metric.closedBall_subset_ball (hn.trans (half_lt_self hδ))).trans hδU

end RicciFlow.VolumeDichotomy.Closing
