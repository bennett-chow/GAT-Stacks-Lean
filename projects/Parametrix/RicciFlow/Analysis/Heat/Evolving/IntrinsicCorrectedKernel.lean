/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResolventModel
import RicciFlow.Analysis.Heat.Evolving.IntrinsicHeatPotentialFormula
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel

/-! # The actual original finite parametrix plus its signed Volterra correction -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual corrected density in the original normed model. Its correction
uses the original signed residual sum and original changing slice volumes. -/
def intrinsicCorrectedKernel
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ)
    (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ) (a z s : ℝ) (p : ℝ × (M × M)) : ℝ :=
  intrinsicNormalParametrix g ψ D ρ N s p +
    intrinsicHeatPotential g ψ D ρ N s p.1
      (fun r v => intrinsicNormalResidualResolvent q₀ g Q ψ D ρ N a z (r, v) (s, p.2.1)) p.2.2

/-- Model transport identifies the actual convolution correction, including
its time endpoints, without replacing any coefficient or integration measure. -/
theorem normalCorrectionPotential_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t) (y : M) :
    d.heatPotential b (fun r => modelChangeMetric e (g r)) Q N s t
        (fun r v => normalResidualResolvent (modelChangeMetric e q₀)
          (fun r => modelChangeMetric e (g r)) Q d.coefficients d.domain d.radius N a z
            (r, v) (s, y)) =
      intrinsicHeatPotential g d.coefficients d.domain d.radius N s t
        (fun r v => intrinsicNormalResidualResolvent q₀ g Q
          d.coefficients d.domain d.radius N a z (r, v) (s, y)) := by
  rw [heatPotential_modelChange]
  funext x
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc a z := by
    rw [uIcc_of_le hst] at hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  apply integral_congr_ae
  filter_upwards with v
  rw [normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
    (r, v) (s, y) hr' hs]

/-- The actual original formula is exactly the constructed corrected kernel
on every ordered pair in the original closed slab. -/
theorem correctedKernel_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t) (y x : M) :
    d.correctedKernel b (modelChangeMetric e q₀) (fun r => modelChangeMetric e (g r)) Q
        N a z s (t, y, x) =
      intrinsicCorrectedKernel q₀ g Q d.coefficients d.domain d.radius N a z s (t, y, x) := by
  unfold NormalParametrixAtlas.correctedKernel intrinsicCorrectedKernel
  rw [normalParametrix_modelChange,
    normalCorrectionPotential_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀ hs ht hst y]

/-- Model transport identifies the actual residual convolution, including
its time endpoints, without replacing any coefficient or integration measure. -/
theorem normalResidualCorrectionPotential_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t) (y : M) :
    d.residualPotential b (fun r => modelChangeMetric e (g r)) Q N s t
        (fun r v => normalResidualResolvent (modelChangeMetric e q₀)
          (fun r => modelChangeMetric e (g r)) Q d.coefficients d.domain d.radius N a z
            (r, v) (s, y)) =
      intrinsicResidualPotential g Q d.coefficients d.domain d.radius N s t
        (fun r v => intrinsicNormalResidualResolvent q₀ g Q
          d.coefficients d.domain d.radius N a z (r, v) (s, y)) := by
  rw [residualPotential_modelChange e b g Q hJ d N hst (hKJ ht)]
  funext x
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc a z := by
    rw [uIcc_of_le hst] at hr
    exact ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  apply integral_congr_ae
  filter_upwards with v
  rw [normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
    (r, v) (s, y) hr' hs]

end HeatParametrix
