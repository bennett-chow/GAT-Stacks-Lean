/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormedNormalCorrection
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixResidual
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolvent
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeModel

/-! # Exact model transport of the original residual iterates and signed sum -/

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

omit [CompactSpace M] in
/-- Every actual residual value at an admissible later time is unchanged by
model transport. The original coefficient family and potential are retained. -/
theorem normalResidualKernel_modelAtlas_eq
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) (p q : ℝ × M) (hp : p.1 ∈ J) :
    normalResidualKernel (fun t => modelChangeMetric e (g t)) Q
        d.coefficients d.domain d.radius N p q =
      intrinsicNormalResidual g Q d.coefficients d.domain d.radius N p q := by
  unfold normalResidualKernel normalCausalResidual intrinsicNormalResidual
  split_ifs with ht
  · exact normalParametrix_heatOperator_modelChange e b g Q hJ d N hp ht p.2 q.2
  · rfl

/-- Each actual convolution iterate is preserved, with the original changing
volume and the original differential residual on the entire closed slab. -/
theorem normalResidualIterate_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (n : ℕ) (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    leftKernelIterate (riemannianSpacetimeMeasure (modelChangeMetric e q₀)
        (fun t => modelChangeMetric e (g t)) a z)
        (normalResidualKernel (fun t => modelChangeMetric e (g t)) Q
          d.coefficients d.domain d.radius N) n p q =
      leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
        (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) n p q := by
  rw [riemannianSpacetimeMeasure_modelChange e q₀ g hJ₀ hg (hKJ.trans hJJ₀)]
  apply leftKernelIterate_congr_on _ (Icc a z ×ˢ univ) _ _ _ _ n p q
    ⟨hp, mem_univ _⟩ ⟨hq, mem_univ _⟩
  · filter_upwards [spacetimeMeasure_ae_time_mem
      (riemannianVolumeMeasure (I := I) (M := M) q₀) a z
      (riemannianSpacetimeDensity q₀ g a z)] with r hr
    exact ⟨hr, mem_univ _⟩
  · intro w hw
    exact normalResidualKernel_modelAtlas_eq e b g Q hJ d N w.1 w.2 (hKJ hw.1.1)

/-- The actual alternating residual sum is preserved on the original closed slab.
Absolute convergence is supplied separately by the genuine residual estimates. -/
theorem normalResidualResolvent_modelChange
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    (N : ℕ) {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    normalResidualResolvent (modelChangeMetric e q₀) (fun t => modelChangeMetric e (g t)) Q
        d.coefficients d.domain d.radius N a z p q =
      intrinsicNormalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z p q := by
  apply tsum_congr
  intro n
  rw [normalResidualIterate_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀ n p q hp hq]

end HeatParametrix
