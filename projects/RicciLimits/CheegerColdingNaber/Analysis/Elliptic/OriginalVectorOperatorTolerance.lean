/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalHarmonicCombinationTolerance
import CheegerColdingNaber.Geometry.Metric.GradientUnitCombinationOperator

/-! One original Gram-error tolerance controls all unit harmonic combinations. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A universal original Gram-error tolerance bounds the canonical
Riemannian-to-Euclidean differential operator norm on the full original B1.
The norm convention is explicit and no vector gradient bound is assumed. -/
theorem exists_pos_original_vector_operator_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (v : M → EuclideanSpace ℝ (Fin k))
    (_ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ v (riemannianBallOf g o 2))
    (_ : ∀ i x, x ∈ riemannianBallOf g o 2 → laplacian (LeviCivita g) g (fun y => v y i) x = 0)
    (_ : ∀ i j, IntegrableOn (fun x =>
      (g.inner x (gradFun g (fun y => v y i) x) (gradFun g (fun y => v y j) x) -
        if i = j then 1 else 0) ^ 2)
      (riemannianBallOf g o 2) (riemannianVolumeMeasure I M g))
    (_ : ∀ i j, (∫ x in riemannianBallOf g o 2,
      (g.inner x (gradFun g (fun y => v y i) x) (gradFun g (fun y => v y j) x) -
        if i = j then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 2)),
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ x ∈ riemannianBallOf g o 1,
      ‖(show TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) v x)‖ ≤ 1 + η := by
  obtain ⟨δ, hδ, hδ1, hgood⟩ :=
    exists_pos_original_harmonic_combination_tolerance (I := I) hn k hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic v hv hharm hGi hG
  have hvc (i : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v y i)
      (riemannianBallOf g o 2) := by
    have hp : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, ℝ) ∞
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
    exact hp.comp_contMDiffOn hv
  have hcomb := hgood M g hg o hRic (fun i y => v y i) hvc hharm hGi hG
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro x hx
  have hx2 := riemannianBallOf_mono g o (by norm_num : (1 : ℝ) ≤ 2) hx
  have hU := isOpen_lt (continuous_riemannianEDist g o) (continuous_const (y := ENNReal.ofReal 2))
  apply norm_mfderiv_le_of_unit_gradient_combinations g v
    ((hv.contMDiffAt (hU.mem_nhds hx2)).mdifferentiableAt (by simp)) (by positivity)
  intro c hc
  exact (hcomb c hc x hx).2
end DifferentialGeometry
