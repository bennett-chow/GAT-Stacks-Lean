/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.TubularEstimate
import RicciFlow.CheegerNaber2015.Stratification.Curvature

/-! # Theorem 7.20 from quantitative stratification and epsilon-regularity -/

noncomputable section
open Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius RegularityScale Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Curvature Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Tensor0SBundle
universe u
local notation "Xn" => Coordinates

/-- For n<1000 the paper's entrywise chart bounds already imply uniform
ellipticity. The single tube estimate uses precisely the exponent chosen after (7.28). -/
theorem exists_uniform_hessian_bound_of_printed_radius_tubes (n : ℕ) (hn : 2 ≤ n) (hd : n < 1000)
    {A q v : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (h4 : q < 4) (hv : 0 < v) :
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
          {y | harmonicRadius g y ≤ ENNReal.ofReal r})) ≤
            ENNReal.ofReal A * ENNReal.ofReal (r ^ ((4+q)/2))) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
      IntegrableOn e (riemannianBallOf g p 1) μ ∧ (⨍ y in riemannianBallOf g p 1, e y ∂μ) ≤ K := by
  let m := Real.sqrt (1-(n:ℝ)/1000)
  let L := Real.sqrt (1+(n:ℝ)/1000)
  have hm : 0 < m := Real.sqrt_pos.mpr (by
    have h : (n:ℝ)<1000 := by exact_mod_cast hd
    linarith)
  obtain ⟨K,hK,H⟩ := exists_uniform_hessian_bound_of_elliptic_radius_tubes.{u} n hn hm
    (show 0 ≤ L from Real.sqrt_nonneg _) hA hq (show q < (4+q)/2 by linarith) hv
  refine ⟨K,hK,?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro hvol hRic hT
  apply H g hg p hvol hRic
  simpa only [m,L,ellipticHarmonicRadius_eq_of_dim_lt g hd] using hT

/-- Theorem 7.20 in dimensions n≥4 from the (n−4)-stratum estimate of Theorem 7.4
and the actual elliptic harmonic-radius conclusion of Theorem 6.1. All constants and
the tolerance are fixed before choosing a manifold and a bounded Poisson solution. -/
theorem exists_uniform_hessian_bound_of_codimension_four_strata (n : ℕ) (hn : 4 ≤ n)
    {m L A q v : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hA : 0 ≤ A) (ε : ℝ)
    (hq : 0 < q) (h4 : q < 4) (hv : 0 < v) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {M : Type u} [MetricSpace M] [ProperSpace M] [ChartedSpace (Xn n) M] [IsManifold (𝓡 n) ∞ M]
      [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g) (p : M),
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      let μ := riemannianVolumeMeasure (𝓡 n) M g
      (∀ x y : M, edist x y = riemannianEDistOf g x y) →
      v ≤ μ.real (riemannianBallOf g p 1) →
      (∀ y : M, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n-1:ℕ):ℝ)) →
      HasQuantitativeStratumTubeBound μ (riemannianBallOf g p 1) n (n-4) ε ((4-q)/2) A →
      (∀ x ∈ riemannianBallOf g p 1, ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
        IsQuantitativelySymmetric ((n-4)+1) ε t x →
          (t : ℝ≥0∞)/2 < ellipticHarmonicRadius g m L x) →
      ∀ f : M → ℝ, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f (riemannianBallOf g p 2) →
      (∀ y ∈ riemannianBallOf g p 2, |f y| ≤ 1) →
      (∀ y ∈ riemannianBallOf g p 2, |laplacian (LeviCivita g) g f y| ≤ 1) →
      let e := fun y => Real.sqrt (normSq0S g y 2 (hessTensorAt g f y)) ^ q
      IntegrableOn e (riemannianBallOf g p 1) μ ∧ (⨍ y in riemannianBallOf g p 1, e y ∂μ) ≤ K := by
  let s := (4+q)/2
  have hqs : q < s := by dsimp only [s]; linarith
  let B := max A (radiusTwoVolumeUpper n) * (2:ℝ)^s
  have hB : 0 ≤ B := mul_nonneg (hA.trans (le_max_left _ _)) (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨K,hK,H⟩ := exists_uniform_hessian_bound_of_elliptic_radius_tubes.{u} n (by omega)
    hm hL hB hq hqs hv
  refine ⟨K,hK,?_⟩
  intro M _ _ _ _ _ _ _ g hg p
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Xn n)) := ⟨by simp only [finrank_euclideanSpace_fin]; omega⟩
  dsimp only
  intro he hvol hRic hQ hreg
  have hRic' := ricci_lower_on_of_norm_bound g (U := univ) (fun y _ => hRic y)
  apply H g hg p hvol hRic
  intro r hr hr1
  have hp : 0 < s/2 := by linarith
  have hQ' : HasQuantitativeStratumTubeBound (riemannianVolumeMeasure (𝓡 n) M g)
      (riemannianBallOf g p 1) n (n-4) ε (4-2*(s/2)) A := by
    rw [show 4-2*(s/2) = (4-q)/2 by dsimp only [s]; ring]
    exact hQ
  simpa only [show 2*(s/2) = s by ring,B] using
    volume_radius_tube_of_codimension_four_stratification g hg p he n finrank_euclideanSpace_fin hn
      (fun y => hRic' y (mem_univ y)) hp hQ' _ hreg hr hr1

end DifferentialGeometry.PoissonHessian
