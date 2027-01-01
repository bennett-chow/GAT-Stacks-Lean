/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashWeightedChart
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashEntropyRescaling
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCompactMass
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeEntropyCore

/-! # The actual rescaled entropy core uses the same transition row -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
attribute [local instance] borelOf

/-- Exact positive-part entropy test on a genuine compact native coordinate
image. It retains the original later pole, earlier slice and transition law. -/
theorem regularNativeKernelBlowup_compact_entropy_test_eq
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
    let A := φ.slice ⟨s,hs.1⟩ '' ((extChartAt (𝓡 φ.dim) p).symm ''
      ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))) ⁻¹'
        ((fun x => regularNativeCoordinateCenter φ p + (r : ℝ) • x) '' K)))
    (∫⁻ x in K, ENNReal.ofReal
      (((-Real.log (regularNativeKernelBlowup φ p t r 1 x) - a + C) *
        regularNativeKernelBlowup φ p t r 1 x) * regularNativePhysicalJacobian φ p t r 1 x)) =
      ∫⁻ y in A, ENNReal.ofReal
        (-Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) - b + C) ∂μ := by
  let : BorelSpace φ.Carrier := borelSpace_borelOf φ.Carrier
  intro s pole μ a b A
  simp only [regularNativePhysicalJacobian,mul_one]
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let x₀ := regularNativeCoordinateCenter φ p
  let T : φ.Coord → φ.Coord := fun x => x₀ + (r : ℝ) • x
  let q : φ.Coord → φ.Carrier := fun z => (extChartAt (𝓡 φ.dim) p).symm (e.symm z)
  let k : φ.Coord → ℝ := fun z => φ.reflectedKernelChart p pole (-s) z
  let j : φ.Coord → ℝ := fun z => chartDensityOnE (φ.metric s) p (e.symm z)
  let v : φ.Coord → ℝ := fun z => -Real.log (k z) - b + C
  have hbefore : s < (pole.time : ℝ) := by
    change (t : ℝ) - (r : ℝ) ^ 2 < (t : ℝ)
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    nlinarith [sq_pos_of_pos hr']
  have hkt := φ.mem_kernelTimes_of_mem_nhdsWithin hI hs.2
    (φ.times_subset hs.1) pole.time.2 hbefore
  have hval (z : φ.Coord) : k z = φ.kernelDensity pole s (q z) := by
    rw [show k z = φ.reflectedKernelChart p pole (-s) z from rfl,
      φ.reflectedKernelChart_apply,neg_neg,
      chartValue_regularPartHeatKernel hI hIl φ pole hs hbefore]
  have hk (z : φ.Coord) : 0 ≤ k z := by
    rw [hval]
    exact φ.kernelDensity_nonneg pole hkt (q z)
  have hj (z : φ.Coord) : 0 ≤ j z := Real.sqrt_nonneg _
  let ψ : F.Slice ⟨s,φ.times_subset hs.1⟩ → ℝ≥0∞ := fun y => ENNReal.ofReal
    (-Real.log (F.regularPartHeatKernel pole ⟨⟨s,φ.times_subset hs.1⟩,y⟩) - b + C)
  have hψval (y : φ.Carrier) : ψ (φ.slice ⟨s,hs.1⟩ y) =
      ENNReal.ofReal (-Real.log (φ.kernelDensity pole s y) - b + C) := by
    dsimp only [ψ]
    exact congrArg (fun k : ℝ => ENNReal.ofReal (-Real.log k - b + C))
      (regularPartHeatKernel_toSpaceTime_eq hI hIl φ pole hs hbefore y)
  have hψ : Measurable (fun y => ψ (φ.slice ⟨s,hs.1⟩ y)) := by
    simp_rw [hψval]
    exact (((φ.continuous_kernelDensity pole hkt).measurable.log.neg.sub_const b).add_const
      C).ennreal_ofReal
  have hTK : IsCompact (T '' K) := hK.image (by dsimp only [T]; fun_prop)
  have htarget : e ⁻¹' (T '' K) ⊆ (extChartAt (𝓡 φ.dim) p).target := by
    intro y hy
    have hh := hadmit hy
    change e.symm (e y) ∈ (extChartAt (𝓡 φ.dim) p).target at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  have htest := regular_kernel_compact_coordinate_test_eq hI hIl φ p pole hs hbefore
    hTK htarget ψ hψ
  have hdilate := dilated_compact_slice_mass_eq (volume : Measure φ.Coord)
    (r : ℝ) (by exact_mod_cast hr) x₀ K hK.measurableSet (fun z => k z * v z) j
  have hvalue (x : φ.Coord) : regularNativeKernelBlowup φ p t r 1 x =
      (r : ℝ)^φ.dim * k (T x) := by
    unfold regularNativeKernelBlowup parabolicRescaleAt
    change (r : ℝ)^φ.dim * φ.reflectedKernelChart p pole
      (-(t : ℝ) + (r : ℝ) ^ 2 * 1) (T x) = _
    congr 2
    dsimp only [s]
    ring
  calc
    _ = ∫⁻ x in K, ENNReal.ofReal
        (((r : ℝ)^Module.finrank ℝ φ.Coord * (k (T x) * v (T x))) * j (T x)) := by
      apply lintegral_congr_ae
      exact ae_of_all _ (fun x => by
        change ENNReal.ofReal (((-Real.log (regularNativeKernelBlowup φ p t r 1 x) - a + C) *
          regularNativeKernelBlowup φ p t r 1 x) * j (T x)) = _
        rw [hvalue,regularNativeCoordinate_finrank]
        dsimp only [v,b,a]
        rw [regularNash_weighted_entropy_rescaling φ.dim (by exact_mod_cast hr)]
        congr 1
        ring)
    _ = ∫⁻ z in T '' K, ENNReal.ofReal ((k z * v z) * j z) := hdilate
    _ = ∫⁻ z in T '' K, ENNReal.ofReal (k z * j z) * ψ (φ.slice ⟨s,hs.1⟩ (q z)) := by
      apply lintegral_congr_ae
      exact ae_of_all _ (fun z => by
        change ENNReal.ofReal (k z * v z * j z) =
          ENNReal.ofReal (k z * j z) * ψ (φ.slice ⟨s,hs.1⟩ (q z))
        rw [hψval (q z),← hval z,← ENNReal.ofReal_mul (mul_nonneg (hk z) (hj z))]
        congr 1
        dsimp only [v]
        ring)
    _ = _ := htest

end RicciFlow.VolumeDichotomy.Closing
