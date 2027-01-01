/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryProductSupportFlux
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.Calculus.MeanValue

/-! # The actual noncompact-cutoff pairing cost

The cutoff in Bamler III v2 `eq_fsetaefs` may be noncompact. Only its
product with the truncated density has compact support. The flux cost is consequently the
cutoff-gradient integral on that support, with no anchor-gradient loss.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine flux pays only the gradient of χ on the product support. -/
theorem splittingTrajectory_product_supported_flux_abs_le
    (g : SmoothRiemannianMetric I M) (y v χ : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y) (hv : Continuous v)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K) (hsupp : Function.support (fun x => v x * χ x) ⊆ K)
    (hunit : ∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ K, |v x| ≤ B) :
    |∫ x, v x * g.inner x (gradientFun g χ x) (gradientFun g y x)
      ∂riemannianVolumeMeasure I M g| ≤
      B * ∫ x in K, Real.sqrt (normGradSqFun g χ x)
        ∂riemannianVolumeMeasure I M g := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let D := fun x => g.inner x (gradientFun g χ x) (gradientFun g y x)
  have hcont : Continuous D := WithBoundary.continuous_g_inner_gradFun_gradFun g hχ hy
  have hi : IntegrableOn (fun x => v x * D x) K μ :=
    (hv.mul hcont).continuousOn.integrableOn_compact hK
  have hj : IntegrableOn (fun x => Real.sqrt (normGradSqFun g χ x)) K μ :=
    (normGradSqFun_continuous g hχ).sqrt.continuousOn.integrableOn_compact hK
  have hprod : tsupport (fun x => v x * χ x) ⊆ K :=
    closure_minimal hsupp hK.isClosed
  have hsupport := (splittingTrajectory_weighted_gradient_support g y v χ hv).trans hprod
  have hzero (x : M) (hx : x ∉ K) : v x * D x = 0 := by
    by_contra hn
    exact hx (hsupport (subset_closure hn))
  have heq : (∫ x, v x * D x ∂μ) = ∫ x in K, v x * D x ∂μ := by
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx,hzero x hx]
  have hp (x : M) (hx : x ∈ K) :
      |v x * D x| ≤ B * Real.sqrt (normGradSqFun g χ x) := by
    have hh := g.abs_metric_inner_le_sqrt_metric_quadratic x
      (gradientFun g χ x) (gradientFun g y x)
    rw [hunit,Real.sqrt_one,mul_one] at hh
    change |D x| ≤ Real.sqrt (normGradSqFun g χ x) at hh
    rw [abs_mul]
    exact mul_le_mul (hbound x hx) hh (abs_nonneg _) hB
  calc
    _ = |∫ x in K, v x * D x ∂μ| := congrArg abs heq
    _ ≤ ∫ x in K, |v x * D x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in K, B * Real.sqrt (normGradSqFun g χ x) ∂μ :=
      setIntegral_mono_on hi.abs (hj.const_mul B) hK.isClosed.measurableSet hp
    _ = _ := integral_const_mul B _

/-- The exact derivative of the actual supported pairing has no anchor cost. -/
theorem splittingTrajectory_product_supported_pairing_derivative_cost
    (g : SmoothRiemannianMetric I M) (y : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y)
    (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0)
    (hunit : ∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1)
    (J : Set ℝ) (hJ : IsOpen J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ r ∈ J, Function.support (fun x => χ x * u r x) ⊆ K)
    {s B : ℝ} (hs : s ∈ J) (hB : 0 ≤ B) (hbound : ∀ x ∈ K, |u s x| ≤ B)
    (htransport : ∀ x, deriv (fun r => u r x) s =
      -g.inner x (gradientFun g (u s) x) (gradientFun g y x)) :
    |deriv (fun r => ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g) s| ≤
      B * ∫ x in K, Real.sqrt (normGradSqFun g χ x)
        ∂riemannianVolumeMeasure I M g := by
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs,mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [(splittingTrajectory_product_supported_pairing_hasDerivAt g y hy hharm J hJ u hu
    χ hχ hK hsupp hs htransport).deriv]
  exact splittingTrajectory_product_supported_flux_abs_le g y (u s) χ hy hus.continuous hχ
    hK (by
      intro x hx
      exact hsupp s hs (by simpa only [mul_comm] using hx)) hunit hB hbound

/-- The actual pairing change is controlled before taking the singular cutoff limit.
The bound contains no derivative of the density or compact anchor. -/
theorem splittingTrajectory_product_supported_pairing_change_cost
    (g : SmoothRiemannianMetric I M) (y : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y)
    (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0)
    (hunit : ∀ x, g.inner x (gradientFun g y x) (gradientFun g y x) = 1)
    (J : Set ℝ) (hJ : IsOpen J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ r ∈ J, Function.support (fun x => χ x * u r x) ⊆ K)
    {a b B : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Icc a b, ∀ x ∈ K, |u s x| ≤ B)
    (htransport : ∀ s ∈ Icc a b, ∀ x, deriv (fun r => u r x) s =
      -g.inner x (gradientFun g (u s) x) (gradientFun g y x)) :
    |(∫ x, χ x * u b x ∂riemannianVolumeMeasure I M g) -
        ∫ x, χ x * u a x ∂riemannianVolumeMeasure I M g| ≤
      B * (b-a) * ∫ x in K, Real.sqrt (normGradSqFun g χ x)
        ∂riemannianVolumeMeasure I M g := by
  let P := fun r => ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g
  let C := ∫ x in K, Real.sqrt (normGradSqFun g χ x)
    ∂riemannianVolumeMeasure I M g
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt P (deriv P s) s :=
    (splittingTrajectory_product_supported_pairing_hasDerivAt g y hy hharm J hJ u hu
      χ hχ hK hsupp (hsub hs) (htransport s hs)).differentiableAt.hasDerivAt
  have hc (s : ℝ) (hs : s ∈ Icc a b) : ‖deriv P s‖ ≤ B*C := by
    simpa only [Real.norm_eq_abs] using
      splittingTrajectory_product_supported_pairing_derivative_cost g y hy hharm hunit J hJ u hu
        χ hχ hK hsupp (hsub hs) hB (hbound s hs) (htransport s hs)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) hc (convex_Icc a b)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hm
  calc
    _ ≤ (B*C)*(b-a) := hm
    _ = _ := by ring

end RicciFlow.VolumeDichotomy.Closing
