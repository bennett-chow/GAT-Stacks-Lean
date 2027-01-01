/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularChartRecenter
import RicciFlow.VolumeDichotomy.CurvatureAtScalarScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # The scale-invariant derivative estimates on recentered regular charts -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scalar time derivatives acquire exactly two inverse powers of the
constant scalar scale. The time derivative is taken at a fixed spatial point. -/
theorem scaled_scalar_time_derivative (hn : normalizedGradientRicciSoliton g f)
    {q : ℝ} (hq : 0 < q) (s : ℝ) (x : M) :
    deriv (fun t => metricScalarAt (localSignScaledMetric hn q hq t) x) s =
      q⁻¹^2 * deriv (fun t => scalarCanonicalScalar hn t x) (s/q) := by
  have hfun : (fun t => metricScalarAt (localSignScaledMetric hn q hq t) x) =
      fun t => q⁻¹ * scalarCanonicalScalar hn (q⁻¹*t) x := by
    funext t
    rw [localSignScaledMetric,metricScalarAt_scaleMetric,div_eq_inv_mul]
    rfl
  rw [hfun,deriv_const_mul_field,deriv_comp_mul_left q⁻¹ (fun t => scalarCanonicalScalar hn t x) s]
  rw [smul_eq_mul,div_eq_inv_mul,pow_two,mul_assoc]

/-- All spatial derivative orders and the fixed-point scalar time derivative
scale with their correct powers, with the original dimensional constants. -/
theorem scaled_curvature_bounds_of_canonical (hn : normalizedGradientRicciSoliton g f)
    {q : ℝ} (hq : 0 < q) {s : ℝ} (hs : s < q) (x : M) (Cj : ℕ → ℝ) (C : ℝ)
    (hj : ∀ j : ℕ, scalarScaleRmDerivativeNorm hn j (s/q) x ≤
      Cj j * (scalarCanonicalScalar hn (s/q) x)^((1 : ℝ) + (j : ℝ)/2))
    (ht : |deriv (fun t => scalarCanonicalScalar hn t x) (s/q)| ≤
      C * (scalarCanonicalScalar hn (s/q) x)^2) :
    let G := localSignScaledMetric hn q hq
    (∀ j : ℕ, curvDerivNorm j (G s) x ≤ Cj j * (metricScalarAt (G s) x)^((1 : ℝ)+(j : ℝ)/2)) ∧
      |deriv (fun t => metricScalarAt (G t) x) s| ≤ C * (metricScalarAt (G s) x)^2 := by
  let S := scalarCanonicalScalar hn (s/q) x
  have hS : 0 ≤ S := scalarCanonicalScalar_nonneg hn ((div_lt_one hq).2 hs) x
  have hR : metricScalarAt (localSignScaledMetric hn q hq s) x = S / q := by
    rw [localSignScaledMetric,metricScalarAt_scaleMetric]
    exact (div_eq_inv_mul S q).symm
  constructor
  · intro j
    have hpow : q^((1 : ℝ)+(j : ℝ)/2) = q * (Real.sqrt q)^j := by
      rw [Real.rpow_add hq,Real.rpow_one,show (j : ℝ)/2 = (1/2 : ℝ)*(j : ℝ) by ring,
        Real.rpow_mul hq.le,Real.rpow_natCast,← Real.sqrt_eq_rpow]
    have he : curvDerivNorm j (scalarCanonicalMetric hn (s/q)) x =
        scalarScaleRmDerivativeNorm hn j (s/q) x := by
      unfold curvDerivNorm scalarScaleRmDerivativeNorm
      rw [← curvNormSq_eq (scalarScaleSolution hn)]
      rfl
    rw [hR,Real.div_rpow hS hq.le,hpow,localSignScaledMetric,curvDerivNorm_scaleMetric,he,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hj j) (by positivity)
  · rw [scaled_scalar_time_derivative hn hq,hR,abs_mul,abs_of_nonneg (sq_nonneg _)]
    convert mul_le_mul_of_nonneg_left ht (sq_nonneg q⁻¹) using 1
    dsimp only [S]
    ring

/-- On any bounded-time sequence of lifted chart points the Appendix A
constants work in the scalar-time metrics, including along sequences for
which the limiting scalar curvature is zero. Only a bounded scalar and the
already established potential ratio are used to enter the original region. -/
theorem zero_avr_recentered_derivative_bounds
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcomparison : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ C : ℝ, ∃ Cj : ℕ → ℝ, 0 < C ∧ (∀ j, 0 < Cj j) ∧
      ∀ (q f₀ s : ℕ → ℝ) (y : ℕ → M) (m L B : ℝ) (hm : 0 < m) (_hL : 0 ≤ L)
        (_hB : 0 ≤ B) (hfloor : ∀ i, m ≤ q i),
        (∀ i, |s i| ≤ L) → (∀ i, s i ≤ m/2) → Tendsto f₀ atTop atTop →
        Tendsto (fun i => q i / f₀ i) atTop (𝓝 0) →
        Tendsto (fun i => scalarCanonicalPotential hn (s i / q i) (y i) / f₀ i) atTop (𝓝 1) →
        let G := fun i => localSignScaledMetric hn (q i) (hm.trans_le (hfloor i))
        (∀ᶠ i in atTop, metricScalarAt (G i (s i)) (y i) ≤ B) →
        ∀ᶠ i in atTop, let S := metricScalarAt (G i (s i)) (y i)
          (∀ j : ℕ, curvDerivNorm j (G i (s i)) (y i) ≤ Cj j * S^((1 : ℝ) + (j : ℝ)/2)) ∧
            |deriv (fun t => metricScalarAt (G i t) (y i)) (s i)| ≤ C*S^2 := by
  obtain ⟨_,F,σ,_,C,Cj,_,_,hσ,_,hC,hCj,_,hregion⟩ :=
    curvature_at_scalar_scale_of_zero_avr hn hdim hzero κ hcomparison hreg hexclude
  refine ⟨C,Cj,hC,hCj,?_⟩
  intro q f₀ s y m L B hm hL hB hfloor hs hforward hf hq hF G hbound
  obtain ⟨hpot,hrat⟩ := localSign_canonical_recenter_sequence hn q f₀ s y hm hL hB hfloor
    (hf.eventually_gt_atTop 0) hs hforward hf hq hF hbound
  filter_upwards [hpot.eventually_ge_atTop F,hpot.eventually_gt_atTop 0,
    hrat.eventually_lt_const hσ] with i hi hfpos hσi
  have hqpos := hm.trans_le (hfloor i)
  have htime : s i < q i := by linarith [hfloor i,hforward i]
  have he : localSignCanonicalPoint hn (s i/q i) (y i) =
      canonicalReferencePoint hn (s i/q i) (y i) := canonicalFlowDiffeomorph_apply ..
  rw [he] at hi hfpos hσi
  have hS := hregion (s i/q i) (y i) ((div_lt_one hqpos).2 htime) hi
    ((div_lt_iff₀ hfpos).mp hσi).le
  exact scaled_curvature_bounds_of_canonical hn hqpos htime (y i) Cj C hS.2.2.1 hS.2.2.2

end RicciFlow.VolumeDichotomy

