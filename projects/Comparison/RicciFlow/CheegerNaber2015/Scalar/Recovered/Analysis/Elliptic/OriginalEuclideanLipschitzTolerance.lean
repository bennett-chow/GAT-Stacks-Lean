/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalRadiusHarmonicCombinationTolerance
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Topology.MetricSpace.EuclideanDirectionalLipschitzBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientLipschitz
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Original Gram errors give sharp joint intrinsic Lipschitz bounds at every radius. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- A positive tolerance chosen before the manifold and radius gives a sharp
Euclidean Lipschitz bound for the original coordinate map on the inner closed
ball. It uses the actual original Gram errors and derived scalar gradient
estimates for all unit directions, with the correct inverse-square Ricci scale. -/
theorem exists_pos_original_euclidean_lipschitz_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {K : ℝ≥0} (hK : 1 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g)
    (o : M) (r : ℝ) (_ : 0 < r),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o (8 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) / (4 * r) ^ 2))
    (v : Fin k → M → ℝ)
    (_ : ∀ j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v j) (riemannianBallOf g o (8 * r)))
    (_ : ∀ j x, x ∈ riemannianBallOf g o (8 * r) →
      laplacian (LeviCivita g) g (v j) x = 0)
    (_ : ∀ j l, IntegrableOn (fun x =>
      (g.inner x (gradFun g (v j) x) (gradFun g (v l) x) - if j = l then 1 else 0) ^ 2)
      (riemannianBallOf g o (8 * r)) (riemannianVolumeMeasure I M g))
    (_ : ∀ j l, (∫ x in riemannianBallOf g o (8 * r),
      (g.inner x (gradFun g (v j) x) (gradFun g (v l) x) - if j = l then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (8 * r))),
    ∀ x y, x ∈ riemannianClosedBallOf g o r → y ∈ riemannianClosedBallOf g o r →
      edist (WithLp.toLp 2 (fun j => v j x)) (WithLp.toLp 2 (fun j => v j y)) ≤
        (K : ℝ≥0∞) * riemannianEDistOf g x y := by
  have hη : 0 < (K : ℝ) - 1 := by
    have hkr : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  obtain ⟨δ, hδ, hδ1, hgood⟩ :=
    exists_pos_original_radius_harmonic_combination_tolerance (I := I) hn k hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o r hr
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hRic v hv hharm hGi hG
  have hscale : 2 * (4 * r) = 8 * r := by ring
  have hcomb := hgood M g hg o (4 * r) (by positivity)
    (by simpa only [hscale] using hRic) v
    (by simpa only [hscale] using hv) (by simpa only [hscale] using hharm)
    (by simpa only [hscale] using hGi) (by simpa only [hscale] using hG)
  have hdir (c : Fin k → ℝ) (hc : (∑ j, c j ^ 2) = 1) :
      LipschitzOnWith K (fun x => ∑ j, c j * v j x) (riemannianClosedBallOf g o r) := by
    have hU := isOpen_lt (continuous_riemannianEDist g o)
      (continuous_const (y := ENNReal.ofReal (8 * r)))
    obtain ⟨hf, _⟩ := contMDiffOn_harmonic_combination g v hU hv hharm c
    have hsub : riemannianBallOf g o (4 * r) ⊆ riemannianBallOf g o (8 * r) :=
      riemannianBallOf_mono g o (by linarith)
    have hgrad : ∀ x ∈ riemannianBallOf g o (4 * r),
        Real.sqrt (g.inner x (gradFun g (fun y => ∑ j, c j * v j y) x)
          (gradFun g (fun y => ∑ j, c j * v j y) x)) ≤ K := by
      intro x hx
      have hh := (hcomb c hc x hx).2
      rw [normGradSqFun_def] at hh
      linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := enorm_sub_le_edist_mul_of_ball_gradient_bound g hg o hr.le
      (show 3 * r < 4 * r by linarith) ((hf.mono hsub).of_le (by simp)) hgrad hx hy
    have hh' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (riemannianEDistOf_ne_top g x y) ENNReal.coe_ne_top) hh
    simp only [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hh'
    change |(∑ j, c j * v j y) - ∑ j, c j * v j x| ≤ dist x y * (K : ℝ) at hh'
    simpa only [Real.dist_eq, abs_sub_comm, mul_comm] using hh'
  have hvec := lipschitzOnWith_euclidean_of_unit_combinations_bound v hdir
  intro x y hx hy
  exact hvec hx hy
end DifferentialGeometry
