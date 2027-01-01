/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedDataLocalCylinders
import RicciFlow.Geometry.Manifold.LocalClosedHeatCharts

/-! # The actual weighted-data evolution is an intrinsic bounded classical heat solution -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable
  (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
    (kernelUncurry K) (kernelDomain M a b))
  (hforward : ∀ t ∈ Ioo s b, ∀ x y, HasDerivWithinAt (fun r => K x r y s)
    (laplacian (LeviCivita (g t)) (g t) (fun z => K z t y s) x) (Icc s b) t)
  (hg : LocallySmoothOn g (Icc a b)) (has : a ≤ s)
  (hpos : ∀ t ∈ Ioc s b, ∀ x y, 0 ≤ K x t y s)
  {F : M → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
  (hi : ∀ t ∈ Ioc s b, ∀ x,
    Integrable (fun y => K x t y s * F y) (riemannianVolumeMeasure I M (g s)))
  (hlocal : ∀ Q : Set M, IsCompact Q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc s b, ∀ x ∈ Q, compactDataEvolution g K s F t x ≤ C)

include hK hforward hg has hpos hF hF0 hi hlocal

/-- The actual weighted-data evolution is jointly intrinsically smooth on the positive-time slab,
with within-smoothness at the original final face. -/
theorem contMDiffOn_weightedDataEvolution_positive :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (compactDataEvolution g K s F)) (Ioc s b ×ˢ univ) := by
  apply RicciFlow.Geometry.Manifold.contMDiffOn_of_local_closed_heat_charts
  intro t ht x
  obtain ⟨d, r, _, hdt, hr, hsm, _⟩ :=
    exists_weightedDataEvolution_local_cylinder hK hforward hg has hpos hF hF0 hi hlocal t ht x
  exact ⟨d, r, hdt, hr, hsm⟩

/-- The actual weighted-data evolution satisfies the original canonical intrinsic heat equation
at every interior positive time. Local compactness supplied the needed derivatives. -/
theorem hasDerivAt_weightedDataEvolution {t : ℝ} (ht : t ∈ Ioo s b) (x : M) :
    HasDerivAt (fun r => compactDataEvolution g K s F r x)
      (laplacian (LeviCivita (g t)) (g t) (compactDataEvolution g K s F t) x) t := by
  have hsm := contMDiffOn_weightedDataEvolution_positive hK hforward hg has hpos hF hF0 hi hlocal
  have hsp : ContMDiff I 𝓘(ℝ, ℝ) ∞ (compactDataEvolution g K s F t) :=
    hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩)
  have htime : ContDiffOn ℝ ∞ (fun r => compactDataEvolution g K s F r x) (Ioc s b) :=
    (hsm.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hr => ⟨hr, mem_univ _⟩)).contDiffOn
  have hd := ((htime.contDiffAt (Ioc_mem_nhds ht.1 ht.2)).differentiableAt
    (by simp)).hasDerivAt
  obtain ⟨d, r, _, hdt, hr, _, heq⟩ :=
    exists_weightedDataEvolution_local_cylinder hK hforward hg has hpos hF hF0 hi hlocal
      t ⟨ht.1, ht.2.le⟩ x
  let z := toEuclidean (extChartAt I x x)
  have hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I x).target := by
    simpa only [z, ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target x
  have hp : euclideanChartPoint (I := I) x (parabolicPoint t z) = x := by
    simp only [euclideanChartPoint, parabolicPoint_space, z,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hid := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    d b g x (compactDataEvolution g K s F) (parabolicPoint t z) hsp hz
  simp only [parabolicPoint_time, parabolicPoint_space, hp] at hid
  have he := heq t ⟨hdt.le, ht.2.le⟩ z (mem_ball_self hr)
  rw [hid, hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (hdt.trans ht.2) t ⟨hdt.le, ht.2.le⟩)] at he
  exact hd.congr_deriv (sub_eq_zero.mp he)


end RicciFlow.Analysis.Heat.Evolving
