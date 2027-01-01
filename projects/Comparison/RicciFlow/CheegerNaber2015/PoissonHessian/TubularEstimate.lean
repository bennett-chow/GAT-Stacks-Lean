/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.CappedScale
import RicciFlow.CheegerNaber2015.PoissonHessian.AverageFromTubes
import RicciFlow.CheegerNaber2015.PoissonHessian.MeanEstimate

/-! # Theorem 7.20 from the harmonic-radius tube estimate (7.25) -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius RegularityScale Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Curvature Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Tensor0SBundle
universe u
local notation "Xn" => Coordinates

/-- The bounded-forcing Poisson theorem at every 0<q<s, from the geometric tube estimate
with power s. The Hessian moment constant is chosen before the manifold and the data. -/
theorem exists_uniform_hessian_bound_of_elliptic_radius_tubes (n : ℕ) (hn : 2 ≤ n)
    {m L A s q v : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hq : 0 < q) (hqs : q < s) (hv : 0 < v) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Xn n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      v ≤ μ.real (riemannianBallOf g p 1) →
      (∀ y : M, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n-1:ℕ):ℝ)) →
      (∀ r : ℝ, 0 < r → r ≤ 1 → μ
        (riemannianTube g r (riemannianBallOf g p 1 ∩
          {y | ellipticHarmonicRadius g m L y ≤ ENNReal.ofReal r})) ≤
            ENNReal.ofReal A * ENNReal.ofReal (r ^ s)) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
      IntegrableOn e (riemannianBallOf g p 1) μ ∧ (⨍ y in riemannianBallOf g p 1, e y ∂μ) ≤ K := by
  obtain ⟨a,C,ha,hC,H⟩ := exists_hessian_charge_below_elliptic_radius.{u} hn hm hL hq.le hv
  let K := momentBoundFromTubes n a C s q A v
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hvol hRic hT f hf hb hΔ
  let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
  let U := riemannianBallOf g p 2
  let B := riemannianBallOf g p 1
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hB : IsOpen B := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hBU : B ⊆ U := riemannianBallOf_mono g p (by norm_num)
  have hE : ContinuousOn e B := by
    intro y hy
    exact ((Real.continuous_rpow_const hq.le).continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hBU hy)))).continuousWithinAt
  have hRic' : ricciBoundedBelowOn g univ (-((n-1:ℕ):ℝ)) :=
    ricci_lower_on_of_norm_bound g (fun y _ => hRic y)
  have hRic'' : ricciBoundedBelowOn g univ (-((n : ℝ) - 1)) := by
    simpa only [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hRic'
  have hlocal := H g hg p hvol (fun z => hRic' z (mem_univ z)) f hf hb hΔ
  have hraw := average_of_radius_charges hn g hg p hRic'' (ellipticHarmonicRadius g m L) ha hC
    hq hqs hA hv hvol hT e (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (hE.aestronglyMeasurable hB.measurableSet) (fun z hz t ht _ => hlocal z hz t ht)
  exact ⟨hraw.1,hraw.2.trans (le_max_right _ _)⟩

end DifferentialGeometry.PoissonHessian
