/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianCorrectionSeries
import RicciFlow.Analysis.IntegralKernel.SeededResolvent

/-!
# The actual seeded residual resolvent equals its correction series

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

/-- The singular actual seed can be moved through the original residual
resolvent series. The resulting spacetime convolution is genuinely integrable
and is exactly the previously Gaussian-controlled alternating correction sum. -/
theorem NormalParametrixAtlas.seededResolvent_eq_correctionSeries
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) {s t : ℝ}
    (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (x y : M) :
    Integrable (fun v => normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z (t, x) v *
      normalResidualResolvent q g (fun _ _ => 0) d.coefficients d.domain d.radius N a z v (s, y))
      (riemannianSpacetimeMeasure q g a z) ∧
    (∫ v, normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z (t, x) v *
      normalResidualResolvent q g (fun _ _ => 0) d.coefficients d.domain d.radius N a z v (s, y)
        ∂riemannianSpacetimeMeasure q g a z) =
      ∑' k, d.seededCorrectionTerm b q g N a z k ((s, t), (x, y)) := by
  let ν := riemannianSpacetimeMeasure q g a z
  let P := normalSeedKernelOnSlab g d.coefficients d.domain d.radius N a z
  let R := normalResidualKernelOnSlab g (fun _ _ => 0) d.coefficients d.domain d.radius N a z
  obtain ⟨V, hV, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q g hJ₀ hg (hKJ.trans hJJ₀)
  obtain ⟨hmR, C, hC, hbR⟩ := d.residualKernelOnSlab_measurable_bound b g hJ₀ hJ hg
    (fun _ _ => 0) contMDiffOn_const hN hKJ
  have hiP := d.seedKernelOnSlab_row_integrable b q g hJ₀ hg N hKJ hJJ₀ ht x
  obtain ⟨hi, hsum⟩ := integrable_seeded_resolvent_and_hasSum
    (riemannianVolumeMeasure (I := I) (M := M) q) a z V hV
    (riemannianSpacetimeDensity q g a z)
    (measurable_riemannianSpacetimeDensity q g hJ₀ hg (hKJ.trans hJJ₀)) hmass
    R hmR C hC hbR
    (normalResidualKernelOnSlab_causal g (fun _ _ => 0) d.coefficients d.domain d.radius N a z)
    (P (t, x)) hiP (s, y) hs.1
  have hae : (fun v => P (t, x) v *
      normalResidualResolvent q g (fun _ _ => 0)
        d.coefficients d.domain d.radius N a z v (s, y)) =ᵐ[ν]
      (fun v => P (t, x) v * leftKernelResolvent ν R v (s, y)) := by
    filter_upwards [spacetimeMeasure_ae_time_mem
      (riemannianVolumeMeasure (I := I) (M := M) q) a z
      (riemannianSpacetimeDensity q g a z)] with v hv
    rw [normalResidualResolvent_eq_truncated q g (fun _ _ => 0) d.coefficients d.domain
      d.radius N a z v (s, y) hv hs]
  have hterm (k : ℕ) : (-1 : ℝ) ^ (k + 1) *
      (∫ v, P (t, x) v * leftKernelIterate ν R k v (s, y) ∂ν) =
        d.seededCorrectionTerm b q g N a z k ((s, t), (x, y)) := by
    apply congrArg (fun r : ℝ => (-1 : ℝ) ^ (k + 1) * r)
    apply integral_congr_ae
    filter_upwards [spacetimeMeasure_ae_time_mem
      (riemannianVolumeMeasure (I := I) (M := M) q) a z
      (riemannianSpacetimeDensity q g a z)] with v hv
    rw [normalResidualIterate_eq_truncated q g (fun _ _ => 0) d.coefficients d.domain
      d.radius N a z k v (s, y) hv hs]
  refine ⟨hi.congr hae.symm, ?_⟩
  calc
    _ = ∫ v, P (t, x) v * leftKernelResolvent ν R v (s, y) ∂ν := integral_congr_ae hae
    _ = ∑' k, (-1 : ℝ) ^ (k + 1) *
        (∫ v, P (t, x) v * leftKernelIterate ν R k v (s, y) ∂ν) := hsum.tsum_eq.symm
    _ = _ := tsum_congr hterm

end HeatParametrix
