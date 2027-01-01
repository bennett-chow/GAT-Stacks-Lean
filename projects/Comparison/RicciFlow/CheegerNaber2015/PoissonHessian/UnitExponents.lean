/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.UnitChartEstimate
import RicciFlow.CheegerNaber2015.PoissonHessian.Subcritical

/-! # The unit-chart estimate for all nonnegative real powers -/

noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Curvature
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.L2 Integral.Measure
  Tensor0SBundle
universe u
variable {n : ℕ}
local notation "Xn" => Coordinates n

/-- The unit elliptic estimate includes the real powers below one by the square bound. -/
theorem exists_unit_chart_poisson_estimate_all_exponents (hn : 2 ≤ n) {m L q : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ 0 ≤ C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace Xn M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) {o : M}
      {φ : OpenPartialHomeomorph Xn M}, IsEllipticChart g m L o 1 φ →
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) → ∀ f : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g o 2) →
      (∀ x ∈ riemannianBallOf g o 2, |f x| ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, |laplacian (LeviCivita g) g f x| ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, Real.sqrt (normGradSqFun g f x) ≤ 1) →
      (∀ x ∈ riemannianBallOf g o 1, ∀ y ∈ riemannianBallOf g o 1,
        |f x - f y| ≤ (riemannianEDistOf g x y).toReal) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      let B := riemannianBallOf g o κ
      (∫⁻ y in B, ENNReal.ofReal (Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q) ∂μ) ≤
        ENNReal.ofReal C * μ B := by
  by_cases h : 1 ≤ q
  · exact exists_unit_chart_poisson_estimate hn hm hL h
  obtain ⟨κ,K,hκ,hκ',hK,H⟩ := exists_unit_chart_poisson_estimate.{u} hn hm hL
    (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨κ,1+K,hκ,hκ',by linarith,?_⟩
  intro M _ _ _ _ _ _ _ g hg o φ hφ hRic f hf hb hΔ hgrad hlip
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let B := riemannianBallOf g o κ
  let e (x : M) := normSq0S g x 2 (hessTensorAt g f x)
  have he (x : M) : 0 ≤ e x := normSq0S_nonneg _ _ _ _
  have hsq := H g hg hφ hRic f hf hb hΔ hgrad hlip
  change (∫⁻ x in B, ENNReal.ofReal (Real.sqrt (e x) ^ (2:ℝ)) ∂μ) ≤ ENNReal.ofReal K * μ B at hsq
  simp only [Real.rpow_ofNat,Real.sq_sqrt (he _)] at hsq
  change (∫⁻ x in B, ENNReal.ofReal (Real.sqrt (e x) ^ q) ∂μ) ≤ ENNReal.ofReal (1+K) * μ B
  calc
    _ ≤ ∫⁻ x in B, 1 + ENNReal.ofReal (e x) ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_add zero_le_one (he x),ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (sqrt_rpow_le_one_add (he x) hq (by linarith))
    _ ≤ _ := by
      rw [lintegral_add_left (f := fun _ => 1) measurable_const _,setLIntegral_const,
        ENNReal.ofReal_add zero_le_one hK,ENNReal.ofReal_one,add_mul,one_mul]
      simpa only [one_mul] using add_le_add (le_refl (μ B)) hsq

end DifferentialGeometry.PoissonHessian
