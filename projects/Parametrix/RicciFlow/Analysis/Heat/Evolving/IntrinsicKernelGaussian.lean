/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AtlasKernelGaussian
import RicciFlow.Analysis.Heat.Evolving.NormedNormalParametrix
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport

/-! # Gaussian remainder for the retained intrinsic normal parametrix -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
open HeatParametrix
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- Every sufficiently high retained normal parametrix has the exact Gaussian
remainder for the original full kernel in its original normed model. The actual
intrinsic formula retains the same coefficients, domain, radius and order. -/
theorem IsEvolvingHeatKernel.intrinsicNormalParametrix_gaussian_remainder
    {g : ℝ → SmoothRiemannianMetric I M} {a z : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a z K) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t))
      (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ D > 0, ∃ c > 0, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |K x t y s -
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        D * (t - s) ^ ((N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) x y).toReal ^ 2 / (c * (t - s))) := by
  have hdim := e.toLinearEquiv.finrank_eq
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  have hloc : MetricFamilyLocallySmoothOn g a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), mem_univ _⟩, fun z => (g z.1).inner z.2,
      hg, fun _ _ _ => rfl⟩
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M :=
    e.toTransContinuousLinearEquiv I M
  have hKG : IsEvolvingHeatKernel G a z K :=
    hK.identity_model_pullback haz hloc Φ.symm (fun _ => rfl)
  obtain ⟨C, _hC, D, hD, c, hc, hb⟩ := hKG.normalParametrix_gaussian_bounds b hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) d (by simpa only [← hdim] using hN)
      hKJ hJJ₀ haz
  refine ⟨D, hD, c, hc, fun s t has hst htz x y => ?_⟩
  simpa only [G, normalParametrix_modelChange, modelChangeMetric_edist, ← hdim]
    using (hb s t has hst htz x y).2.2

end RicciFlow.Analysis.Heat.Evolving
