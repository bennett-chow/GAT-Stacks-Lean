/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixDelta
import RicciFlow.Analysis.Heat.Evolving.NormedNormalParametrix

/-! # Two-sided intrinsic approximate identities in an arbitrary normed model -/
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

/-- Both uniform delta laws and both whole-slab absolute-mass bounds for the
actual intrinsic normal formula in the original arbitrary normed model. The
Euclidean realization preserves the original metric volumes and the exact same
coefficients, cutoff domain, radius and finite order. -/
theorem intrinsicNormalParametrix_two_sided_delta_and_absolute_mass
    (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a < z) (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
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
  have hdim := e.toLinearEquiv.finrank_eq
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  have h := d.two_sided_delta_and_absolute_mass b (fun t => modelChangeMetric e (g t))
    hJ₀ hJ (modelChangeMetric_contMDiffOn e g J₀ hg) N haz hKJ hJJ₀
  simpa only [normalParametrix_modelChange, modelChangeMetric_volume] using h

end HeatParametrix
