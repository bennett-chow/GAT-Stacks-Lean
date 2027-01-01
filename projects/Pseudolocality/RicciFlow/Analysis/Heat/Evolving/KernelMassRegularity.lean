/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMassLocalCylinders
import RicciFlow.Geometry.Manifold.LocalClosedHeatCharts

/-! # The actual mass is an intrinsic bounded classical heat solution -/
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
  (hmass : ∀ t ∈ Ioc s b, ∀ x,
    Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
    (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1)

include hK hforward hg has hpos hmass

/-- The actual mass is jointly intrinsically smooth on the positive-time slab,
with within-smoothness at the original final face. -/
theorem contMDiffOn_kernelMassEvolution_positive :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelMassEvolution g K s)) (Ioc s b ×ˢ univ) := by
  apply RicciFlow.Geometry.Manifold.contMDiffOn_of_local_closed_heat_charts
  intro t ht x
  obtain ⟨d, r, _, hdt, hr, hsm, _⟩ :=
    exists_kernelMassEvolution_local_cylinder hK hforward hg has hpos hmass t ht x
  exact ⟨d, r, hdt, hr, hsm⟩

/-- The actual mass satisfies the original canonical intrinsic heat equation
at every interior positive time. Local compactness supplied the needed derivatives. -/
theorem hasDerivAt_kernelMassEvolution {t : ℝ} (ht : t ∈ Ioo s b) (x : M) :
    HasDerivAt (fun r => kernelMassEvolution g K s r x)
      (laplacian (LeviCivita (g t)) (g t) (kernelMassEvolution g K s t) x) t := by
  have hsm := contMDiffOn_kernelMassEvolution_positive hK hforward hg has hpos hmass
  have hsp : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelMassEvolution g K s t) :=
    hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩)
  have htime : ContDiffOn ℝ ∞ (fun r => kernelMassEvolution g K s r x) (Ioc s b) :=
    (hsm.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hr => ⟨hr, mem_univ _⟩)).contDiffOn
  have hd := ((htime.contDiffAt (Ioc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨d, r, _, hdt, hr, _, heq⟩ :=
    exists_kernelMassEvolution_local_cylinder hK hforward hg has hpos hmass t ⟨ht.1, ht.2.le⟩ x
  let z := toEuclidean (extChartAt I x x)
  have hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I x).target := by
    simpa only [z, ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target x
  have hp : euclideanChartPoint (I := I) x (parabolicPoint t z) = x := by
    simp only [euclideanChartPoint, parabolicPoint_space, z,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hid := RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    d b g x (kernelMassEvolution g K s) (parabolicPoint t z) hsp hz
  simp only [parabolicPoint_time, parabolicPoint_space, hp] at hid
  have he := heq t ⟨hdt.le, ht.2.le⟩ z (mem_ball_self hr)
  rw [hid, hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (hdt.trans ht.2) t ⟨hdt.le, ht.2.le⟩)] at he
  exact hd.congr_deriv (sub_eq_zero.mp he)

/-- The actual mass is a classical heat solution on its entire original closed
slab, with initial datum one. Its initial continuity uses the fixed compact-test
barrier; its final continuity comes from the local compactness argument. -/
theorem kernelMassEvolution_isHeatSolution (hsb : s ≤ b)
    (hbarrier : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      ∃ D : ℝ, ∀ t ∈ Ioc s b, ∀ x,
        |(∫ y, K x t y s * f y ∂riemannianVolumeMeasure I M (g s)) - f x| ≤ D * (t - s)) :
    IsHeatSolution g s b (fun _ => 1) (kernelMassEvolution g K s) := by
  have hsm := contMDiffOn_kernelMassEvolution_positive hK hforward hg has hpos hmass
  refine ⟨?_, ?_, fun t ht =>
    hasDerivAt_kernelMassEvolution hK hforward hg has hpos hmass ht, ?_⟩
  · rintro ⟨t, x⟩ hp
    by_cases ht : t = s
    · subst t
      exact continuousWithinAt_kernelMassEvolution_initial hsb hpos
        (fun t ht x => (hmass t ht x).1) (fun t ht x => (hmass t ht x).2) hbarrier x
    · have hst : s < t := lt_of_le_of_ne hp.1.1 (Ne.symm ht)
      apply (hsm.continuousOn (t, x) ⟨⟨hst, hp.1.2⟩, mem_univ x⟩).mono_of_mem_nhdsWithin
      have hn : {q : ℝ × M | s < q.1} ∈ 𝓝 (t, x) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hst
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hqt
      exact ⟨⟨hqt, hq.1.2⟩, mem_univ _⟩
  · intro t ht
    exact (hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun _ => ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩)).of_le (by decide)
  · intro x
    simp [kernelMassEvolution]

end RicciFlow.Analysis.Heat.Evolving
