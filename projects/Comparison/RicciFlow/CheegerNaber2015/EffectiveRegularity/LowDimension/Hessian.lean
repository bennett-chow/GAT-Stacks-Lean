/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.RadiusTubes
import RicciFlow.CheegerNaber2015.EffectiveRegularity.HessianBound
import RicciFlow.CheegerNaber2015.PoissonHessian.LowDimension
import RicciFlow.CheegerNaber2015.PoissonHessian.Subcritical
import RicciFlow.CheegerNaber2015.PoissonHessian.TubularEstimate

/-! The full subcritical exponent range for Poisson Hessians under the original geometric data. -/
noncomputable section
open Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PoissonHessian
open Geometry.Riemannian Analysis HarmonicRadius Geometry.Operator Geometry.Connection
  Geometry.Curvature
  Integral.Measure Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In dimensions two and three the bounded Poisson estimate holds for every
positive finite exponent, with a constant depending on the dimension, volume and exponent. -/
theorem exists_poisson_hessian_bound_in_dimensions_two_three {n : ℕ}
    (hn : 2 ≤ n) (hn₃ : n ≤ 3) {v q : ℝ}
    (hv : 0 < v) (hq : 0 < q) :
    ∃ K > 0, ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      v ≤ μ.real (riemannianBallOf g p 1) →
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
      IntegrableOn e (riemannianBallOf g p 1) μ ∧ (⨍ y in riemannianBallOf g p 1, e y ∂μ) ≤ K := by
  obtain ⟨A, hA, HA⟩ := exists_low_dimensional_harmonic_radius_tubes (by omega : 0 < n) hn₃ hv
    (show 0 < q + 1 by linarith)
  obtain ⟨K, hK, H⟩ := exists_uniform_hessian_bound_of_elliptic_radius_tubes.{0} n hn
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) hA.le hq
    (by linarith : q < q + 1) hv
  refine ⟨K, hK, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hV hRic
  exact H g hg p hV hRic (HA M g hg p hRic hV)

/-- The full subcritical Poisson Hessian estimate (7.21) in all dimensions. -/
theorem exists_poisson_hessian_bound_all_dimensions {n : ℕ} (hn : 0 < n) {v q : ℝ}
    (hv : 0 < v) (hq : 0 ≤ q) (hq4 : q < 4) :
    ∃ K > 0, ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      v ≤ μ.real (riemannianBallOf g p 1) →
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
      IntegrableOn e (riemannianBallOf g p 1) μ ∧ (⨍ y in riemannianBallOf g p 1, e y ∂μ) ≤ K := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  by_cases hzero : q = 0
  · subst q
    refine ⟨1, zero_lt_one, ?_⟩
    intro M _ _ _ _ _ _ _ g hg p
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure (𝓡 n) M g
    let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    dsimp only
    intro _ _ f _ _ _
    simp only [Real.rpow_zero]
    have hb : μ (riemannianBallOf g p 1) ≠ ⊤ := (measure_mono (show riemannianBallOf g p 1 ⊆
      riemannianClosedBallOf g p 1 from fun x hx =>
        (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le)).trans_lt
        (hg.closedEBall_isCompact p 1).measure_lt_top |>.ne
    refine ⟨integrableOn_const hb, ?_⟩
    rw [setAverage_eq, setIntegral_const]
    change (μ.real (riemannianBallOf g p 1))⁻¹ * (μ.real (riemannianBallOf g p 1) * 1) ≤ 1
    by_cases hV : μ.real (riemannianBallOf g p 1) = 0 <;> simp [hV]
  have hq₀ := hq.lt_of_ne (Ne.symm hzero)
  by_cases h : 4 ≤ n
  · exact exists_uniform_poisson_hessian_bound h hv hq₀ hq4
  by_cases h₂ : 2 ≤ n
  · exact exists_poisson_hessian_bound_in_dimensions_two_three h₂ (by omega) hv hq₀
  refine ⟨1, zero_lt_one, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  dsimp only
  intro _ _ f hf _ hΔ
  refine ⟨?_, unit_mean_hessian_le_one_of_dim_le_one (by simp; omega) p hf hΔ hq⟩
  let L := riemannianClosedBallOf g p 1
  have hL : IsCompact L := hg.closedEBall_isCompact _ _
  have hU : IsOpen (riemannianBallOf g p 2) :=
    isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hLU : L ⊆ riemannianBallOf g p 2 := fun x hx =>
    (show riemannianEDistOf g p x ≤ ENNReal.ofReal 1 from hx).trans_lt (by norm_num)
  have hH : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g f x)) L := fun x hx =>
    (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hLU hx)).continuousWithinAt
  exact (((Real.continuous_rpow_const hq).comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn hH)).integrableOn_compact (μ := μ) hL).mono_set
    (fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx).le)

end DifferentialGeometry.PoissonHessian
