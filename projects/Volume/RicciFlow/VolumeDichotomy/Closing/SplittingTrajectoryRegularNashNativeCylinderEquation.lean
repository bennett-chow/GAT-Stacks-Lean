/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeScaledEquation
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeSmooth

/-! # The actual normalized kernel equation on fixed rescaled cylinders -/
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Every fixed positive-age cylinder is eventually admitted by the actual
regular chart, and the true density blowups satisfy its closed-time cylinder
equation. The physical volume-rate window is fixed before the scale and
cylinder points. No supplied PDE or coefficient bound is assumed. -/
theorem eventually_regularNativeKernelBlowup_cylinder_equation
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (ht : (t : ℝ) ∈ φ.openTimes) (htI : I ∈ 𝓝 (t : ℝ))
    {a₀ b₀ : ℝ} (ha₀ : a₀ < (t : ℝ)) (hb₀ : (t : ℝ) < b₀)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n in atTop, ∀ σ ∈ Icc a b, ∀ y ∈ Metric.ball (0 : φ.Coord) R,
      cylinderOperator a b (EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ)
        (fun s x => Matrix.of (fun i j =>
          regularNativeRescaledPrincipal φ p t (r n) i j (parabolicPoint s x)))
        (fun s x => ∑ i, regularNativeRescaledDrift φ p t (r n) i (parabolicPoint s x) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)))) ℝ i)
        (regularNativeKernelBlowup φ p t (r n)) σ y =
          regularNativeRescaledPotential φ p t (r n) a₀ b₀ (parabolicPoint σ y) *
            regularNativeKernelBlowup φ p t (r n) σ y := by
  let x₀ := regularNativeCoordinateCenter φ p
  let U : Set φ.Coord := (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
    (extChartAt (𝓡 φ.dim) p).target
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage
    (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm.continuous
  have hx : x₀ ∈ U := by
    change (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (toEuclidean ((extChartAt (𝓡 φ.dim) p) p)) ∈ (extChartAt (𝓡 φ.dim) p).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_extChartAt_target p
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hball : Metric.closedBall x₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδU
  have hspace : ∀ᶠ n in atTop, (r n : ℝ) * R < δ / 2 := by
    have hh : Tendsto (fun n => (r n : ℝ) * R) atTop (𝓝 0) := by simpa using hlim.mul_const R
    exact hh.eventually (Iio_mem_nhds (half_pos hδ))
  have hto : φ.openTimes ∈ 𝓝 (t : ℝ) := by
    rw [← nhdsWithin_eq_nhds.mpr htI]
    exact φ.openTimes_mem_nhdsWithin t ht
  have ht₀ : Tendsto (fun n => (t : ℝ) - (r n : ℝ) ^ 2 * (b + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub ((hlim.pow 2).mul_const (b + 1))
  have ht₂ : Tendsto (fun n => (t : ℝ) - (r n : ℝ) ^ 2 * (a / 2)) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.sub ((hlim.pow 2).mul_const (a / 2))
  have hsm := eventually_regularNativeKernelBlowup_smooth_on_cylinder hI hIl φ p t ht htI r hr hlim
    (a := a / 2) (b := b + 1) (R := R + 1) (half_pos ha) (by linarith)
  filter_upwards [hspace, ht₀.eventually hto, ht₂.eventually hto,
    ht₀.eventually (Ioi_mem_nhds ha₀), ht₂.eventually (Iio_mem_nhds hb₀), hsm]
    with n hn h₀ h₂ hleft hright hsmooth
  intro σ hσ y hy
  have hrn : (0 : ℝ) < r n := by exact_mod_cast hr n
  have hsquare : 0 < (r n : ℝ) ^ 2 := sq_pos_of_pos hrn
  let τ₀ := (t : ℝ) - (r n : ℝ) ^ 2 * (b + 1)
  let τ₂ := (t : ℝ) - (r n : ℝ) ^ 2 * (a / 2)
  have h02 : τ₀ < τ₂ := by
    have hh := mul_lt_mul_of_pos_left (show a / 2 < b + 1 by linarith) hsquare
    dsimp only [τ₀,τ₂]
    linarith
  have hpt : τ₂ < (t : ℝ) := by
    have hh := mul_pos hsquare (half_pos ha)
    dsimp only [τ₂]
    linarith
  have hclock : -(t : ℝ) + (r n : ℝ) ^ 2 * σ ∈ Ioo (-τ₂) (-τ₀) := by
    have hl := mul_lt_mul_of_pos_left ((half_lt_self ha).trans_le hσ.1) hsquare
    have hu := mul_lt_mul_of_pos_left (hσ.2.trans_lt (show b < b + 1 by linarith)) hsquare
    constructor <;> dsimp only [τ₀,τ₂] <;> linarith
  have hy' : x₀ + (r n : ℝ) • y ∈ Metric.ball x₀ (δ / 2) := by
    have hyN : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    apply Metric.mem_ball.mpr
    calc
      dist (x₀ + (r n : ℝ) • y) x₀ = (r n : ℝ) * ‖y‖ := by
        simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg (r n).coe_nonneg]
      _ < (r n : ℝ) * R := mul_lt_mul_of_pos_left hyN hrn
      _ < δ / 2 := hn
  have heq := regularNativeKernelBlowup_nondivergence_equation hI hIl φ p t (r n) (hr n)
    hball hleft hright h₀ h₂ h02 hpt hclock hy'
  let v := regularNativeKernelBlowup φ p t (r n)
  have hywide : y ∈ Metric.ball (0 : φ.Coord) (R + 1) :=
    (Metric.ball_subset_ball (by linarith : R ≤ R + 1)) hy
  have hjoint : ContDiffAt ℝ ∞ (Function.uncurry v) (σ,y) := hsmooth.contDiffAt
    (prod_mem_nhds (Icc_mem_nhds ((half_lt_self ha).trans_le hσ.1)
      (hσ.2.trans_lt (by linarith : b < b + 1))) (Metric.isOpen_ball.mem_nhds hywide))
  have htime : ContDiffAt ℝ ∞ (fun s => v s y) σ :=
    ContDiffAt.comp (f := fun s : ℝ => (s,y)) (g := Function.uncurry v) σ hjoint (by fun_prop)
  have hderiv := (htime.differentiableAt (by norm_num)).derivWithin
    ((uniqueDiffOn_Icc hab) σ hσ)
  have hbridge := cylinderOperator_eq_time_sub_euclidean_terms a b
    (fun s x => Matrix.of (fun i j => regularNativeRescaledPrincipal φ p t (r n) i j
      (parabolicPoint s x)))
    (fun s x i => regularNativeRescaledDrift φ p t (r n) i (parabolicPoint s x))
    v (parabolicPoint σ y)
  simp only [parabolicPoint_time, parabolicPoint_space] at hbridge
  rw [hbridge, hderiv]
  unfold parabolicNondivergenceOperator parabolicVariableMatrixOperator
    parabolicLowerOrderTerm parabolicPotentialTerm at heq
  simp only [Pi.sub_apply, Pi.add_apply, smul_eq_mul] at heq
  change parabolicTimeDerivative v (parabolicPoint σ y) -
    parabolicVariableMatrixLap (regularNativeRescaledPrincipal φ p t (r n)) v (parabolicPoint σ y) -
    (parabolicDriftTerm (regularNativeRescaledDrift φ p t (r n)) v (parabolicPoint σ y) +
      regularNativeRescaledPotential φ p t (r n) a₀ b₀ (parabolicPoint σ y) * v σ y) = 0 at heq
  change parabolicTimeDerivative v (parabolicPoint σ y) -
    parabolicVariableMatrixLap (regularNativeRescaledPrincipal φ p t (r n)) v (parabolicPoint σ y) -
    parabolicDriftTerm (regularNativeRescaledDrift φ p t (r n)) v (parabolicPoint σ y) =
      regularNativeRescaledPotential φ p t (r n) a₀ b₀ (parabolicPoint σ y) * v σ y
  linarith only [heq]

end RicciFlow.VolumeDichotomy.Closing
