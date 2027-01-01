/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.LowDimension
import RicciFlow.CheegerNaber2015.Stratification.OriginalTubeTheorem

/-! # The Einstein part of Theorem 1.8 from the scaled harmonic regularity input -/

noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle HarmonicRadius

universe u

/-- The (1.10) constant is uniform in the base manifold. The only open geometric
implication in this result is the harmonic-radius assertion at the symmetric scales. -/
theorem exists_einstein_regularityScale_tube_of_symmetric_scales {n : ℕ}
    (h4 : 4 ≤ n) {v q ε m L : ℝ} (hv : 0 < v) (hq : 0 < q) (hq2 : q < 2) (hε : 0 < ε)
    (hm : 0 < m) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M) (c : ℝ), HasEinsteinConstantOn g univ c →
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ (n : ℝ) - 1) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by simpa using (by omega : n ≠ 0)⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      (∀ x ∈ riemannianBallOf g p 1, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
        IsQuantitativelySymmetric (n - 3) ε s x → (s : ℝ≥0∞) / 2 < ellipticHarmonicRadius g m L x) →
      ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g (riemannianTube g r
        (riemannianBallOf g p 1 ∩ {x | regularityScale g x ≤ r})) ≤
          ENNReal.ofReal C * ENNReal.ofReal (r ^ (2 * q)) := by
  have hn : 0 < n := by omega
  obtain ⟨D, hD, HT⟩ := exists_quantitative_stratum_tube_bound.{u} hn hv hε
    (show 0 < 4 - 2 * q by linarith)
  let A := max D (radiusTwoVolumeUpper n) * (2 : ℝ) ^ (2 * q)
  have hA : 0 ≤ A := mul_nonneg (hD.le.trans (le_max_left ..)) (by positivity)
  obtain ⟨C, hC, HC⟩ := exists_einstein_regularityScale_tube_of_ellipticHarmonicRadius.{u}
    hn hm hL (show 0 ≤ 2 * q by linarith) hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p c hE hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvB
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  have hd : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hreg
  have hRic' : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact fun x v => ricciLower_of_hilbertSchmidt_bound g hRic x (mem_univ x) v
  have he (x y : M) : edist x y = riemannianEDistOf g x y := rfl
  apply HC g hg p c hE hRic
  intro r hr hr1
  apply volume_radius_tube_of_codimension_four_stratification g hg p he n hd h4 hRic' hq
    (HT (n - 4) M g hg hRic' p hvB) _ _ hr hr1
  simpa only [show n - 4 + 1 = n - 3 by omega] using hreg

end DifferentialGeometry
