/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashScaledEntropyTest
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCap

/-! # Comparing a physical positive entropy core with its actual row -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The zero-density case is retained in the weighted potential inequality. -/
theorem weighted_potential_nonneg_of_kernel_cap {K C a : ℝ}
    (hK : 0 ≤ K) (hcap : K ≤ Real.exp (C - a)) :
    0 ≤ (-Real.log K - a + C) * K := by
  by_cases hz : K = 0
  · simp only [hz,mul_zero,le_refl]
  · have hp : 0 < K := lt_of_le_of_ne hK (Ne.symm hz)
    have hl := (Real.log_le_iff_le_exp hp).mpr hcap
    exact mul_nonneg (by linarith) hK

/-- A nonnegative coordinate core is bounded by the actual nonnegative
row integral through its literal extended-nonnegative test comparison.
No local integrability or global coordinate mass is postulated. -/
theorem integral_nonnegative_core_le_of_lintegral_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : Integrable g ν) (hg0 : ∀ᵐ y ∂ν, 0 ≤ g y)
    (hle : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν) :
    (∫ x, f x ∂μ) ≤ ∫ y, g y ∂ν := by
  have hb := norm_integral_le_lintegral_norm (μ := μ) f
  have hn : (fun x => ENNReal.ofReal ‖f x‖) = (fun x => ENNReal.ofReal (f x)) := by
    funext x
    rw [Real.norm_eq_abs,abs_of_nonneg (hf x)]
  rw [hn,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hf)] at hb
  have he := ofReal_integral_eq_lintegral_ofReal hg hg0
  have hfinite : (∫⁻ y, ENNReal.ofReal (g y) ∂ν) ≠ ⊤ := by
    rw [← he]
    exact ENNReal.ofReal_ne_top
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := hb
    _ ≤ (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal := ENNReal.toReal_mono hfinite hle
    _ = _ := by rw [← he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0)]

universe u
attribute [local instance] borelOf

/-- A genuine physical compact entropy core is bounded by the shifted
expectation of the very same native transition row. The only analytic
inputs are its actual integrability and fixed potential floor. -/
theorem regularNativeKernelBlowup_compact_entropy_le_expectation
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) (hr : 0 < r)
    (hs : (t : ℝ) - (r : ℝ) ^ 2 ∈ φ.openTimes)
    (K : Set φ.Coord) (hK : IsCompact K)
    (hadmit : (fun x => regularNativeCoordinateCenter φ p + (r : ℝ) • x) '' K ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target) (C : ℝ) :
    let s := (t : ℝ) - (r : ℝ) ^ 2
    let pole := φ.toSpaceTime (p,t)
    let μ := F.kernel ⟨s,φ.times_subset hs.1⟩ pole.time (by
      change (t : ℝ) - (r : ℝ) ^ 2 ≤ (t : ℝ); nlinarith [sq_nonneg (r : ℝ)]) pole.point
    let a := (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi)
    let b := (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi * (r : ℝ) ^ 2)
    let pot : F.Slice ⟨s,φ.times_subset hs.1⟩ → ℝ := fun y =>
      -Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) - b
    Integrable pot μ → (∀ᵐ y ∂μ, -C ≤ pot y) →
      (∫ x in K, ((-Real.log (regularNativeKernelBlowup φ p t r 1 x) - a + C) *
        regularNativeKernelBlowup φ p t r 1 x) * regularNativePhysicalJacobian φ p t r 1 x) ≤
          (∫ y, pot y ∂μ) + C := by
  let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  intro s pole μ a b pot hL1 hFloor
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hbefore : s < (pole.time : ℝ) := by
    change (t : ℝ) - (r : ℝ) ^ 2 < (t : ℝ)
    nlinarith [sq_pos_of_pos hr']
  have : IsProbabilityMeasure μ :=
    (F.markov ⟨s,φ.times_subset hs.1⟩ pole.time hbefore.le).isProbabilityMeasure pole.point
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) pole.time.2 hbefore
  have hcapAE : ∀ᵐ y ∂μ,
      F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩ ≤ Real.exp (C - b) := by
    filter_upwards [hFloor] with y hy
    apply Real.le_exp_of_log_le
    change -C ≤ -Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) - b at hy
    linarith
  have hcap := regular_kernel_cap_of_transition_ae_cap hI hIl φ pole hs hbefore
    (Real.exp_pos (C - b)).le hcapAE
  have hpoint (y : φ.Carrier) :
      0 ≤ (-Real.log (φ.kernelDensity pole s y) - b + C) * φ.kernelDensity pole s y := by
    apply weighted_potential_nonneg_of_kernel_cap (φ.kernelDensity_nonneg pole hkt y)
    have he := regularPartHeatKernel_toSpaceTime_eq hI hIl φ pole hs hbefore y
    rw [← he]
    exact hcap y
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let T : φ.Coord → φ.Coord := fun x => regularNativeCoordinateCenter φ p + (r : ℝ) • x
  let q : φ.Coord → φ.Carrier := fun x => (extChartAt (𝓡 φ.dim) p).symm (e.symm (T x))
  let f : φ.Coord → ℝ := fun x =>
    ((-Real.log (regularNativeKernelBlowup φ p t r 1 x) - a + C) *
      regularNativeKernelBlowup φ p t r 1 x) * regularNativePhysicalJacobian φ p t r 1 x
  have hvalue (x : φ.Coord) : regularNativeKernelBlowup φ p t r 1 x =
      (r : ℝ)^φ.dim * φ.kernelDensity pole s (q x) := by
    simpa only [mul_one] using regularNativeKernelBlowup_eq_actual_density hI hIl φ p t r 1 x
      (by simpa only [mul_one] using hs) (by
        nlinarith [sq_pos_of_pos hr'])
  have hf (x : φ.Coord) : 0 ≤ f x := by
    apply mul_nonneg ?_ (Real.sqrt_nonneg _)
    rw [hvalue]
    change 0 ≤ (-Real.log ((r : ℝ)^φ.dim * φ.kernelDensity pole s (q x)) -
      (φ.dim : ℝ) / 2 * Real.log (4 * Real.pi) + C) *
        ((r : ℝ)^φ.dim * φ.kernelDensity pole s (q x))
    rw [regularNash_weighted_entropy_rescaling φ.dim hr']
    exact mul_nonneg (pow_nonneg hr'.le _) (hpoint (q x))
  have hG : Integrable (fun y => pot y + C) μ := hL1.add (integrable_const C)
  have hG0 : ∀ᵐ y ∂μ, 0 ≤ pot y + C := hFloor.mono fun _ hy => by linarith
  have ht := regularNativeKernelBlowup_compact_entropy_test_eq
    hI hIl φ p t r hr hs K hK hadmit C
  let A := φ.slice ⟨s,hs.1⟩ '' ((extChartAt (𝓡 φ.dim) p).symm '' (e ⁻¹' (T '' K)))
  change (∫⁻ x in K, ENNReal.ofReal (f x)) =
    ∫⁻ y in A, ENNReal.ofReal (pot y + C) ∂μ at ht
  have hNN : (∫⁻ x in K, ENNReal.ofReal (f x)) ≤
      ∫⁻ y, ENNReal.ofReal (pot y + C) ∂μ :=
    ht.trans_le (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hb := integral_nonnegative_core_le_of_lintegral_le
    (volume.restrict K) μ f (fun y => pot y + C) hf hG hG0 hNN
  calc
    _ ≤ ∫ y, pot y + C ∂μ := hb
    _ = _ := by rw [integral_add hL1 (integrable_const C)]; simp

end RicciFlow.VolumeDichotomy.Closing
