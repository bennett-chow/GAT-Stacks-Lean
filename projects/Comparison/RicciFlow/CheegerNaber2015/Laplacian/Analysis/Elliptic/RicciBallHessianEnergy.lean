/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.RicciCutoffGap
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BochnerEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! Intrinsic Hessian energy on nested balls with a geometrically constructed cutoff. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual local harmonicity and Ricci control give an interior Hessian bound
with the inverse-square transition-width coefficient. No cutoff is supplied. -/
theorem integral_closedBall_hessian_le_of_ricci_gradient_oscillation
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {a b κ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (hκ : 0 ≤ κ)
    (hκn : κ ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2) (-κ))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o 2))
    (hharm : ∀ x ∈ riemannianBallOf g o 2, laplacian (LeviCivita g) g u x = 0)
    (c : ℝ) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g u x))
      (riemannianClosedBallOf g o a) (riemannianVolumeMeasure I M g) ∧
    (∫ x in riemannianClosedBallOf g o a, normSq0S g x 2 (hessTensorAt g u x)
      ∂riemannianVolumeMeasure I M g) ≤
      Analysis.ricciCutoffGapBound (Module.finrank ℝ E) / (b - a) ^ 2 / 2 *
        (∫ x in riemannianClosedBallOf g o ((a + b) / 2), |normGradSqFun g u x - c|
          ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x in riemannianClosedBallOf g o ((a + b) / 2), normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let U := riemannianBallOf g o 2
  let K := riemannianClosedBallOf g o ((a + b) / 2)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o _
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 2)).mpr (by linarith))
  have hAK : riemannianClosedBallOf g o a ⊆ K :=
    riemannianClosedBallOf_mono _ _ (by linarith)
  have hRic' : ricciBoundedBelowOn g U (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hκn)
      (metric_inner_self_nonneg g x v)).trans (hRic x hx v)
  obtain ⟨χ, hχ, _, hχs, hχr, hχone, _, hχl⟩ :=
    exists_smooth_ricci_cutoff_between_radii g hg hn o ha hab hb hRic'
  refine ⟨integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hAK hu, ?_⟩
  have hh := setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff g
    ((hg.closedEBall_isCompact o a).isClosed.measurableSet) hK hU hu hχ hχs hKU
    (fun x => (hχr x).1) (fun x => (hχr x).2) hχone hκ
    (fun x _ => by
      have hx := hχl x
      rw [laplacian_levi_eq g hχ x] at hx
      exact hx) hharm (fun x hx => hRic x (hKU (hχs hx))) c
  simpa only [K, normGradSqFun_def] using! hh
end DifferentialGeometry
