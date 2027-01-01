/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalSeedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolvent
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeChain

/-!
# Actual geometric Volterra terms as ordered changing-volume chains

The original finite parametrix is reordered into later-endpoint-first form
and zero-truncated only outside the closed carrier and positive-gap domain.
The diagonal singularity does not require a pointwise bound on the seed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open HeatKernel
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The original geometric residual iterate is convolved with the same actual
finite parametrix seed. The original untruncated residual is retained. -/
def NormalParametrixAtlas.seededResidualTerm
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J)
    (N : ℕ) (a z : ℝ) (n : ℕ) (p w : ℝ × M) : ℝ :=
  ∫ v, normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z p v *
    leftKernelIterate (riemannianSpacetimeMeasure q g a z)
      (normalResidualKernel g (fun _ _ => 0) d.coefficients d.domain d.radius N) n v w
        ∂riemannianSpacetimeMeasure q g a z

/-- Geometry supplies every input for the actual ordered integral formula:
seed row integrability, joint measurability, causal support and residual bound.
The original residual iterate, not just an abstract majorant, occurs on the left. -/
theorem NormalParametrixAtlas.seededResidualTerm_eq_ordered
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (n : ℕ)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (x y : M) :
    let P := normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z
    let R := normalResidualKernelOnSlab g (fun _ _ => 0) d.coefficients d.domain d.radius N a z
    Integrable (fun v => P (t, x) v *
      leftKernelIterate (riemannianSpacetimeMeasure q g a z)
        (normalResidualKernel g (fun _ _ => 0) d.coefficients d.domain d.radius N) n v (s, y))
      (riemannianSpacetimeMeasure q g a z) ∧
    IntegrableOn (fun v : Fin (n + 1) → ℝ => ∫ w : Fin (n + 1) → M,
      realKernelChainProduct (spacetimeChainFactor (Function.update (fun _ => R) 0 P)
        (n + 1) s t v) (n + 1) x y w
          ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i))))
      (orderedTimeSimplex (n + 1) s t)
      (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) ∧
    d.seededResidualTerm b q g N a z n (t, x) (s, y) =
      ∫ v : Fin (n + 1) → ℝ in orderedTimeSimplex (n + 1) s t,
        ∫ w : Fin (n + 1) → M, realKernelChainProduct
          (spacetimeChainFactor (Function.update (fun _ => R) 0 P) (n + 1) s t v)
          (n + 1) x y w
            ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (v i)))
              ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)) := by
  dsimp only
  let P := normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z
  let R := normalResidualKernelOnSlab g (fun _ _ => 0) d.coefficients d.domain d.radius N a z
  obtain ⟨hmR, C, _hC, hbR⟩ := d.residualKernelOnSlab_measurable_bound b g hJ₀ hJ hg
    (fun _ _ => 0) contMDiffOn_const hN hKJ
  have hmP := d.seedKernelOnSlab_measurable b g (fun _ _ => 0) N hKJ
  have hiP := d.seedKernelOnSlab_row_integrable b q g hJ₀ hg N hKJ hJJ₀ ht x
  obtain ⟨hi, htime, he⟩ := seeded_riemannian_convolution_eq_ordered_chain q g hJ₀ hg
    (hKJ.trans hJJ₀) n P R hmP hmR hbR
    (normalSeedKernelOnSlab_causal g d.coefficients d.domain d.radius N a z)
    (normalResidualKernelOnSlab_causal g (fun _ _ => 0) d.coefficients d.domain d.radius N a z)
    hs.1 ht.2 x y hiP
  have hae : (fun v => P (t, x) v * leftKernelIterate (riemannianSpacetimeMeasure q g a z)
      (normalResidualKernel g (fun _ _ => 0) d.coefficients d.domain d.radius N) n v (s, y)) =ᵐ[
      riemannianSpacetimeMeasure q g a z]
      (fun v => P (t, x) v *
        leftKernelIterate (riemannianSpacetimeMeasure q g a z) R n v (s, y)) := by
    filter_upwards [spacetimeMeasure_ae_time_mem
      (riemannianVolumeMeasure (I := I) (M := M) q) a z
      (riemannianSpacetimeDensity q g a z)] with v hv
    rw [normalResidualIterate_eq_truncated q g (fun _ _ => 0) d.coefficients d.domain
      d.radius N a z n v (s, y) hv hs]
  exact ⟨hi.congr hae.symm, htime, (integral_congr_ae hae).trans he⟩

end HeatParametrix
