/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatAdjointTest
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiAdjoint
import RicciFlow.VolumeDichotomy.RegularityWeakHeatInteriorStatement

/-! # The fixed reference density in the genuine weak parabolic operator -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The inverse change of volume is jointly smooth on the original open
time domain, independently of the weak solution. -/
theorem regularityHormander_density_swap_smooth
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {J : Set ℝ} (hJ : IsOpen J) (hG : LocallySmoothOn G J) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => riemannianVolumeDensity (G z.1) q z.2) (J ×ˢ univ) := by
  have hρ := riemannianVolumeDensity_family_contMDiffOn q G hJ
    (chartGramMatrix_joint_contMDiffOn G J hG.contMDiffOn)
  apply (hρ.inv₀ (fun z _ => (riemannianVolumeDensity_pos q (G z.1) z.2).ne')).congr
  exact fun z _ => eq_inv_of_mul_eq_one_right (riemannianVolumeDensity_mul_swap q (G z.1) z.2)

/-- Multiplying a fixed-reference test by `dvol_q/dvol_G(t)` cancels the
moving volume rate in the heat adjoint. No Ricci-flow equation is assumed.
This is the time-independent reference-measure identity used for Weyl. -/
theorem regularityHormander_fixed_reference_heat_adjoint
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {J : Set ℝ} (hJ : IsOpen J) (hG : LocallySmoothOn G J) {φ : ℝ → M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) (x : M) :
    heatAdjoint G (fun s y => riemannianVolumeDensity (G s) q y*φ s y) t x =
      -riemannianVolumeDensity (G t) q x *
        (deriv (fun s => φ s x) t + regularityFixedVolumeAdjoint q (G t) (φ t) x) := by
  have hd := hasDerivAt_riemannianVolumeDensity_swap_of_chartGram_contMDiffOn q hJ
    (chartGramMatrix_joint_contMDiffOn G J hG.contMDiffOn) ht x
  have htime : DifferentiableAt ℝ (fun s => φ s x) t :=
    ((hφ.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
  have hp := (hd.mul htime.hasDerivAt).deriv
  have hs := congrArg (fun z : ℝ => z * laplacian (LeviCivita (G t)) (G t)
    (fun y => riemannianVolumeDensity (G t) q y*φ t y) x)
    (riemannianVolumeDensity_mul_swap (G t) q x)
  change deriv (fun s => riemannianVolumeDensity (G s) q x * φ s x) t = _ at hp
  unfold heatAdjoint regularityFixedVolumeAdjoint
  rw [hp]
  nlinarith only [hs]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The genuine fixed q-chart density is positive, smooth and independent
of time. It is the weight converting the native test to a Euclidean test. -/
theorem regularityHormander_fixed_chart_density
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) :
    ContDiffOn ℝ ∞ (chartDensityOnE q α) (extChartAt 𝓘(ℝ, E) α).target ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, E) α).target, 0 < chartDensityOnE q α y := by
  refine ⟨chartDensityOnE_contDiffOn q α,?_⟩
  intro y hy
  exact chartDensity_pos q α (extChartAt_symm_mem_trivializationAt_baseSet α hy)

/-- In the genuine Euclidean chart the fixed-reference test is multiplied
by the fixed q-density, not the moving G-density. The resulting coordinate
formal adjoint is exactly the native fixed-volume adjoint with a minus sign. -/
theorem regularityHormander_fixed_density_chart_adjoint
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {J : Set ℝ} (hJ : IsOpen J) (hG : LocallySmoothOn G J) {φ : ℝ → M → ℝ}
    (hφ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry φ) (J ×ˢ univ))
    (α : M) {p : ℝ × E} (hp : p ∈ J ×ˢ (extChartAt 𝓘(ℝ, E) α).target) :
    positiveSourceIshiiCoordinateAdjoint G α
      (fun z => chartDensityOnE q α z.2*φ z.1 ((extChartAt 𝓘(ℝ, E) α).symm z.2)) p =
      -chartDensityOnE q α p.2 *
        (deriv (fun s => φ s ((extChartAt 𝓘(ℝ, E) α).symm p.2)) p.1 +
          regularityFixedVolumeAdjoint q (G p.1) (φ p.1) ((extChartAt 𝓘(ℝ, E) α).symm p.2)) := by
  let D : RealTimeInterval :=
    { carrier := J, regular := J, initial := p.1, initial_mem := hp.1,
      regular_subset := Subset.rfl, regular_isOpen := hJ,
      regular_mem_nhds := fun ht => hJ.mem_nhds ht }
  have hg : MetricFamilySmoothOn D G := metricFamilySmoothOn_of_contMDiffOn D G hG.contMDiffOn
  let ψ := fun s y => riemannianVolumeDensity (G s) q y*φ s y
  have hψ : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry ψ) (J ×ˢ univ) :=
    (regularityHormander_density_swap_smooth q G hJ hG).mul hφ
  let F := fun z : ℝ × E => chartDensityOnE q α z.2*φ z.1 ((extChartAt 𝓘(ℝ, E) α).symm z.2)
  let W := fun z : ℝ × E => chartDensityOnE (G z.1) α z.2*ψ z.1 ((extChartAt 𝓘(ℝ, E) α).symm z.2)
  have he : F =ᶠ[𝓝 p] W := by
    filter_upwards [(hJ.prod (isOpen_extChartAt_target α)).mem_nhds hp] with z hz
    have hx : (extChartAt 𝓘(ℝ, E) α).symm z.2 ∈ (chartAt E α).source := by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) α).map_target hz.2
    dsimp only [F,W,ψ,chartDensityOnE]
    rw [← mul_assoc,chartDensity_mul_riemannianVolumeDensity q (G z.1) α hx]
  have hh := chart_heat_adjoint_eq hg hJ (fun _ ht => ht) hψ α hp
  change positiveSourceIshiiCoordinateAdjoint G α W p =
    chartDensityOnE (G p.1) α p.2*heatAdjoint G ψ p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2) at hh
  change positiveSourceIshiiCoordinateAdjoint G α F p = _
  rw [positiveSourceIshiiCoordinateAdjoint_congr G α he,hh,
    regularityHormander_fixed_reference_heat_adjoint q G hJ hG hφ hp.1]
  have hx : (extChartAt 𝓘(ℝ, E) α).symm p.2 ∈ (chartAt E α).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) α).map_target hp.2
  have hd := chartDensity_mul_riemannianVolumeDensity q (G p.1) α hx
  change chartDensityOnE (G p.1) α p.2 * (-riemannianVolumeDensity (G p.1) q
      ((extChartAt 𝓘(ℝ, E) α).symm p.2) * _) = _
  rw [show chartDensityOnE (G p.1) α p.2 =
    chartDensity (G p.1) α ((extChartAt 𝓘(ℝ, E) α).symm p.2) from rfl]
  rw [show chartDensityOnE q α p.2 =
    chartDensity q α ((extChartAt 𝓘(ℝ, E) α).symm p.2) from rfl]
  convert congrArg (fun z : ℝ => -z *
    (deriv (fun s => φ s ((extChartAt 𝓘(ℝ, E) α).symm p.2)) p.1 +
      regularityFixedVolumeAdjoint q (G p.1) (φ p.1)
        ((extChartAt 𝓘(ℝ, E) α).symm p.2))) hd using 1
  ring

end RicciFlow.VolumeDichotomy
