/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Smooth
import RicciFlow.Analysis.Manifold.Coarea.RegularValueContinuity

/-! # The actual distribution density on regular points -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The pushforward of actual volume restricted to regular points has the
actual reciprocal-gradient level density. No assertion is made about the
possibly singular contribution of critical points. -/
theorem map_regular_volume_eq_withDensity (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
      {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}).map f =
    volume.withDensity (fun s : ℝ => ∫⁻ x in
      {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      (ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x)
        (gradientFun g f x))))⁻¹ ∂riemannianHausdorffMeasure g n) := by
  ext A hA
  rw [Measure.map_apply hf.continuous.measurable hA, withDensity_apply _ hA]
  let R : Set M := {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0}
  let w : M → ℝ≥0∞ := (f ⁻¹' A).indicator (fun _ => 1)
  have hw : Measurable w := measurable_const.indicator (hA.preimage hf.continuous.measurable)
  have h := (coarea_regular_points_inverse_gradient g hf hw).2
  have hl : (∫⁻ x in R, w x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ((riemannianVolumeMeasure (I := I) (M := M) g).restrict R) (f ⁻¹' A) := by
    dsimp only [w]
    rw [lintegral_indicator (hA.preimage hf.continuous.measurable)]
    simp only [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [← hl, h, ← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ A
  · rw [Set.indicator_of_mem hs]
    apply setLIntegral_congr_fun
      ((DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
        (hf.of_le (by simp))).measurableSet.compl.inter
          (isClosed_eq hf.continuous continuous_const).measurableSet)
    intro x hx
    have hxA : x ∈ f ⁻¹' A := by
      change f x ∈ A
      have hxs : f x = s := hx.2
      rw [hxs]
      exact hs
    simp only [w, Set.indicator_of_mem hxA, one_div]
  · rw [Set.indicator_of_notMem hs]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem
      ((DifferentialGeometry.Topology.Morse.isClosed_criticalPoints_of_contMDiff_one f
        (hf.of_le (by simp))).measurableSet.compl.inter
          (isClosed_eq hf.continuous continuous_const).measurableSet)] with x hx
    have hxA : x ∉ f ⁻¹' A := by
      change f x ∉ A
      have hxs : f x = s := hx.2
      rw [hxs]
      exact hs
    simp only [w, Set.indicator_of_notMem hxA, ENNReal.zero_div, Pi.zero_apply]

/-- At a positive regular value the nonnegative density is the nonnegative
real embedding of the actual finite reciprocal-gradient level integral. -/
theorem regular_density_eq_ofReal (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {s : ℝ} (hs : 0 < s) (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    (∫⁻ x in {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} ∩ {x | f x = s},
      (ENNReal.ofReal (Real.sqrt (g.inner x (gradientFun g f x)
        (gradientFun g f x))))⁻¹ ∂riemannianHausdorffMeasure g n) =
    ENNReal.ofReal (∫ x in {x | f x = s},
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
        ∂riemannianHausdorffMeasure g n) := by
  have hsub : {x | f x = s} ⊆ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} :=
    fun x hx => hreg x hx
  rw [inter_eq_right.mpr hsub, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_level_inverseGradient g hf hc hs hreg)
    (Filter.Eventually.of_forall (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)))]
  apply setLIntegral_congr_fun (isClosed_eq hf.continuous continuous_const).measurableSet
  intro x hx
  have hp := (metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x).mpr (hreg x hx)
  dsimp only
  rw [ENNReal.ofReal_inv_of_pos hp]

/-- Actual volume over a measurable set of positive regular values is given
by the finite real reciprocal-gradient density, embedded in nonnegative reals. -/
theorem measure_preimage_eq_lintegral_inverseGradient
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {A : Set ℝ} (hA : MeasurableSet A) (hpos : ∀ s ∈ A, 0 < s)
    (hreg : ∀ s ∈ A, ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    riemannianVolumeMeasure (I := I) (M := M) g (f ⁻¹' A) =
      ∫⁻ s in A, ENNReal.ofReal (∫ x in {x | f x = s},
        (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
          ∂riemannianHausdorffMeasure g n) := by
  have he := congrArg (fun μ : Measure ℝ => μ A) (map_regular_volume_eq_withDensity g hf)
  rw [Measure.map_apply hf.continuous.measurable hA,
    Measure.restrict_apply (hA.preimage hf.continuous.measurable), withDensity_apply _ hA] at he
  have hsub : f ⁻¹' A ⊆ {x | mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0} :=
    fun x hx => hreg (f x) hx x rfl
  rw [inter_eq_left.mpr hsub] at he
  refine he.trans ?_
  apply setLIntegral_congr_fun hA
  intro s hs
  exact regular_density_eq_ofReal g hf hc (hpos s hs) (hreg s hs)

end RicciFlow.Analysis.Manifold.Coarea
