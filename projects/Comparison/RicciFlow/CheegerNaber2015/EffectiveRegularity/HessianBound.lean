import RicciFlow.CheegerNaber2015.EffectiveRegularity.HarmonicTubes
import RicciFlow.CheegerNaber2015.PoissonHessian.TubularEstimate

/-! The full subcritical exponent range for Poisson Hessians under the original geometric data. -/
noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Theorem 7.20 in dimension at least four, with all constants chosen before the
manifold and the bounded Poisson solution. -/
theorem exists_uniform_poisson_hessian_bound {n : ℕ} (hn : 4 ≤ n) {v q : ℝ}
    (hv : 0 < v) (hq : 0 < q) (hq4 : q < 4) :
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
  let s := (q + 4) / 2
  have hqs : q < s := by dsimp [s]; linarith
  obtain ⟨A, hA, HA⟩ := exists_elliptic_harmonic_radius_tube_bound hn hv (hq.trans hqs)
    (show s < 4 by dsimp [s]; linarith)
  obtain ⟨K, hK, H⟩ := exists_uniform_hessian_bound_of_elliptic_radius_tubes.{0} n (by omega)
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) hA.le hq hqs hv
  refine ⟨K, hK, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hV hRic
  exact H g hg p hV hRic (HA M g hg p hRic hV)

end DifferentialGeometry.PoissonHessian
