/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixDelta
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixResidual

/-! # The original all-order finite-parametrix residual packet -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- Every finite truncation of the same actual zero-potential atlas is jointly
smooth at positive gap, has the exact uniform differential residual power, both
uniform continuous-test delta laws and both whole-slab absolute masses. The
original normed model and actual volume measures are retained throughout. -/
theorem intrinsicNormalParametrix_finite_residual_packet
    (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a < z) (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × (ℝ × (M × M)) =>
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N z.1 z.2)
      {z | z.1 < z.2.1 ∧ z.2.1 ∈ J} ∧
    (∃ A ≥ 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g (fun _ _ => 0)
        (intrinsicNormalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        A * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) ∧
    (∃ A ≥ 1, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z →
      (∀ x : M, (∫ y, |intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ A) ∧
      (∀ y : M, (∫ x, |intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ A)) ∧
    ∀ φ : M → ℝ, Continuous φ → ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → t - s < δ →
      (∀ x : M, |(∫ y,
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ y
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) - φ x| < ε) ∧
      (∀ y : M, |(∫ x,
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) - φ y| < ε) := by
  have hd := intrinsicNormalParametrix_two_sided_delta_and_absolute_mass e b g hJ₀ hJ hg d N
    haz hKJ hJJ₀
  exact ⟨intrinsicNormalParametrix_contMDiffOn_of_modelAtlas e b g d N,
    intrinsicNormalParametrix_residual_pointwise_bound e b g hJ₀ hJ hg
      (fun _ _ => 0) contMDiffOn_const d N hKJ, hd.1, hd.2⟩

end HeatParametrix
