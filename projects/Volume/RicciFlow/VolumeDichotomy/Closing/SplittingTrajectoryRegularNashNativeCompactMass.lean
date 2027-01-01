/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeMass

/-! # Exact mass of the actual rescaled compact chart patch -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The literal dilation Jacobian is retained in the equality, with no
assumption on total mass or on values outside the displayed compact patch. -/
theorem dilated_compact_slice_mass_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    (r : ℝ) (hr : 0 < r) (x₀ : V) (K : Set V) (hK : MeasurableSet K)
    (k j : V → ℝ) :
    (∫⁻ x in K, ENNReal.ofReal
      ((r ^ Module.finrank ℝ V * k (x₀ + r • x)) * j (x₀ + r • x)) ∂μ) =
      ∫⁻ y in (fun x => x₀ + r • x) '' K, ENNReal.ofReal (k y * j y) ∂μ := by
  let T : V → V := fun x => x₀ + r • x
  let L : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  have hderiv (x : V) : HasFDerivAt T L x := by
    simpa only [T,L,smul_apply,ContinuousLinearMap.id_apply] using L.hasFDerivAt.const_add x₀
  have hinj : Function.Injective T := by
    intro x y hxy
    have h := congrArg (fun v : V => r⁻¹ • v) (add_left_cancel hxy)
    simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using h
  have hdet : |L.det| = r ^ Module.finrank ℝ V := by
    simp [L,ContinuousLinearMap.det,LinearMap.det_smul,
      abs_of_nonneg (pow_nonneg hr.le _)]
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hK
    (fun x _ => (hderiv x).hasFDerivWithinAt) hinj.injOn
    (fun y => ENNReal.ofReal (k y * j y))
  rw [hdet] at hchange
  change (∫⁻ x in K, ENNReal.ofReal ((r ^ Module.finrank ℝ V * k (T x)) * j (T x)) ∂μ) = _
  have hchange : (∫⁻ y in T '' K, ENNReal.ofReal (k y * j y) ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal |L.det| * ENNReal.ofReal (k (T x) * j (T x)) ∂μ :=
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hK
      (fun x _ => (hderiv x).hasFDerivWithinAt) hinj.injOn
      (fun y => ENNReal.ofReal (k y * j y))
  rw [hdet] at hchange
  simp_rw [mul_assoc,ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  exact hchange.symm

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Exact identification with the same actual moving-pole transition row.
The evolving physical Jacobian multiplies the rescaled kernel; it never
changes the normalized heat-potential logarithm. -/
theorem regularNativeKernelBlowup_compact_weighted_mass_eq
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times)
    (r : ℝ≥0) (hr : 0 < r) (σ : ℝ)
    (hs : (t : ℝ) - (r : ℝ) ^ 2 * σ ∈ φ.openTimes)
    (hbefore : (t : ℝ) - (r : ℝ) ^ 2 * σ < (t : ℝ))
    (K : Set φ.Coord) (hK : IsCompact K)
    (hadmit : (fun x => regularNativeCoordinateCenter φ p + (r : ℝ) • x) '' K ⊆
      (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) p).target) :
    (∫⁻ x in K, ENNReal.ofReal (regularNativeKernelBlowup φ p t r σ x *
      chartDensityOnE (φ.metric ((t : ℝ) - (r : ℝ) ^ 2 * σ)) p
        ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
          (regularNativeCoordinateCenter φ p + (r : ℝ) • x)))) =
      F.kernel ⟨(t : ℝ) - (r : ℝ) ^ 2 * σ,φ.times_subset hs.1⟩
        (φ.toSpaceTime (p,t)).time hbefore.le (φ.toSpaceTime (p,t)).point
        (φ.slice ⟨(t : ℝ) - (r : ℝ) ^ 2 * σ,hs.1⟩ ''
          ((extChartAt (𝓡 φ.dim) p).symm ''
            ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))) ⁻¹'
              ((fun x => regularNativeCoordinateCenter φ p + (r : ℝ) • x) '' K)))) := by
  let s : ℝ := (t : ℝ) - (r : ℝ) ^ 2 * σ
  let pole := φ.toSpaceTime (p,t)
  let x₀ := regularNativeCoordinateCenter φ p
  let e := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
  let T : φ.Coord → φ.Coord := fun x => x₀ + (r : ℝ) • x
  let k : φ.Coord → ℝ := fun x => φ.reflectedKernelChart p pole (-s) x
  let j : φ.Coord → ℝ := fun x => chartDensityOnE (φ.metric s) p (e.symm x)
  have hTK : IsCompact (T '' K) := hK.image (by dsimp [T]; fun_prop)
  have htarget : e ⁻¹' (T '' K) ⊆ (extChartAt (𝓡 φ.dim) p).target := by
    intro y hy
    have hh := hadmit hy
    change e.symm (e y) ∈ (extChartAt (𝓡 φ.dim) p).target at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  have hmass := regular_kernel_compact_coordinate_mass_eq hI hIl φ p pole hs hbefore hTK htarget
  have hdilate := dilated_compact_slice_mass_eq (volume : Measure φ.Coord)
    (r : ℝ) (by exact_mod_cast hr) x₀ K hK.measurableSet k j
  have hvalue (x : φ.Coord) : regularNativeKernelBlowup φ p t r σ x =
      (r : ℝ)^φ.dim * k (T x) := by
    unfold regularNativeKernelBlowup parabolicRescaleAt
    change (r : ℝ)^φ.dim * φ.reflectedKernelChart p pole
      (-(t : ℝ) + (r : ℝ) ^ 2 * σ) (T x) = _
    congr 2
    dsimp only [s]
    ring
  calc
    _ = ∫⁻ x in K, ENNReal.ofReal
        (((r : ℝ)^Module.finrank ℝ φ.Coord * k (T x)) * j (T x)) := by
      apply lintegral_congr_ae
      exact ae_of_all _ (fun x => by
        change ENNReal.ofReal (regularNativeKernelBlowup φ p t r σ x * j (T x)) =
          ENNReal.ofReal (((r : ℝ)^Module.finrank ℝ φ.Coord * k (T x)) * j (T x))
        rw [hvalue,regularNativeCoordinate_finrank])
    _ = ∫⁻ y in T '' K, ENNReal.ofReal (k y * j y) := hdilate
    _ = _ := hmass

end RicciFlow.VolumeDichotomy.Closing
