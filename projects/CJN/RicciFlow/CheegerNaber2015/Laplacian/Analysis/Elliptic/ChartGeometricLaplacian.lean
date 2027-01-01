/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ChartVossWeylFlux

/-! The actual geometric Laplacian of a chart-defined local function. -/
noncomputable section
open MeasureTheory Set Filter Manifold
open scoped ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DeGiorgi DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The coordinate divergence formula for a locally smooth function pulled
back by the actual chart; no global smoothness of the function is assumed. -/
theorem laplacian_chart_comp_eq_flux
    (g : SmoothRiemannianMetric I M) (a : M) {Ω : Set V}
    (hΩ : IsOpen Ω) (hΩT : Ω ⊆ chartTargetEuclid (I := I) a)
    {v : V → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) {x : M}
    (hx : x ∈ (extChartAt I a).source)
    (hxy : toEuclidean (E := E) (extChartAt I a x) ∈ Ω) :
    laplacian (Connection.LeviCivita g) g
      (fun z => v (toEuclidean (E := E) (extChartAt I a z))) x =
      (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
          (smoothGradField v z)) i)
        (toEuclidean (E := E) (extChartAt I a x)) (EuclideanSpace.single i 1)) /
          densityOnEuclid g a (toEuclidean (E := E) (extChartAt I a x)) := by
  let e := toEuclidean (E := E)
  let f : M → ℝ := fun z => v (e (extChartAt I a z))
  let U := (extChartAt I a).source ∩ (fun z => e (extChartAt I a z)) ⁻¹' Ω
  have hU : IsOpen U := by
    exact (continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) (hΩ.preimage e.continuous)
  have hf : ContMDiffOn I 𝓘(ℝ) ∞ f U := by
    intro z hz
    have hvz := (hv.contDiffAt (hΩ.mem_nhds hz.2)).contMDiffAt
    have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e (extChartAt I a z) :=
      e.contDiff.contMDiff.contMDiffAt
    exact (hvz.comp z (he.comp z (contMDiffAt_extChartAt' (by
      simpa only [extChartAt_source (I := I) a] using hz.1)))).contMDiffWithinAt
  rw [laplacian_eq_chartVossWeyl_of_contMDiffOn g a hU (show x ∈ U from ⟨hx, hxy⟩)
    hf (by rwa [extChartAt_source (I := I) a] at hx)]
  rw [chartVossWeyl_eq_euclidean_flux g a f hx]
  let w : V → ℝ := fun z => f ((extChartAt I a).symm (e.symm z))
  have hw : EqOn w v Ω := by
    intro z hz
    change v (e (extChartAt I a ((extChartAt I a).symm (e.symm z)))) = v z
    rw [(extChartAt I a).right_inv (toEuclidean_symm_mem_target (hΩT hz)),
      e.apply_symm_apply]
  have hgrad (z : V) (hz : z ∈ Ω) : smoothGradField w z = smoothGradField v z := by
    have heq : w =ᶠ[𝓝 z] v := by
      filter_upwards [hΩ.mem_nhds hz] with t ht
      exact hw ht
    simp only [smoothGradField, heq.fderiv_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
        (smoothGradField w z)) i) =ᶠ[𝓝 (e (extChartAt I a x))]
      (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
        (smoothGradField v z)) i) := by
    filter_upwards [hΩ.mem_nhds hxy] with z hz
    rw [hgrad z hz]
  exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq.fderiv_eq
end DifferentialGeometry.Analysis.Laplacian.MetricExtension
