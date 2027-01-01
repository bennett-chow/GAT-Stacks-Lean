/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationIntegral

/-! # Restricting a global positive-source inequality to compact sets

The existing finite-weight interface asks for measurable compactly supported
weights increasing to one. When global comparison has already been proved,
ordinary compact indicators meet this interface. This argument only uses
monotonicity of nonnegative integrals.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact restrictions of one S-finite kernel, including the terminal row. -/
def compactRestrictionsOfKernel (κ : M → Kernel ℝ M) [∀ x, IsSFiniteKernel (κ x)] :
    DirichletDensityExhaustion (fun x t => κ x t) := by
  classical
  refine {
    kernel := κ
    sfinite := fun x => inferInstance
    kernel_eq := fun _ _ _ => rfl
    weight := fun _ n _ => (compactCovering M n).indicator (fun _ => 1)
    measurable := fun _ n => ?_
    monotone := fun _ _ i j hij y => ?_
    supremum := fun _ _ y => ?_
    domain := compactCovering M
    compact := isCompact_compactCovering M
    support := fun _ n _ y _ hy => indicator_of_notMem hy _ }
  · exact Measurable.comp
      (measurable_const.indicator (isCompact_compactCovering M n).measurableSet) measurable_snd
  · by_cases hy : y ∈ compactCovering M i
    · simp only [indicator_of_mem hy,indicator_of_mem (compactCovering_subset M hij hy),le_refl]
    · simp only [indicator_of_notMem hy,zero_le]
  · apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hy : y ∈ compactCovering M n <;> simp [hy]
    · obtain ⟨n,hn⟩ := exists_mem_compactCovering y
      exact le_iSup_of_le n (by simp [hn])

/-- For any admissible finite weights, the global inequality bounds each
of their truncations. All slice and time integrals use the same kernel. -/
theorem finiteSourceComparison_of_positiveSourceComparison
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {μ : M → ℝ → Measure M}
    (e : DirichletDensityExhaustion μ) (H : PositiveSourceDuhamelComparisonStatement hn μ) :
    FiniteDirichletSourceComparisonStatement hn μ e := by
  intro x s hs U Q hU hQ hspace hU0 hQ0 hpde n
  obtain ⟨hi,hr,ht,hb⟩ := H x s hs U Q hU hQ hspace hU0 hQ0 hpde
  have hq : ∀ᵐ t ∂volume.restrict (Icc s 0), ∀ y, 0 ≤ Q t y :=
    (ae_restrict_mem measurableSet_Icc).mono (fun t h => hQ0 t h)
  have hfull := positiveSourceSaturation_compact_lintegral_of_integral_bound
    (μ x s) (μ x) (volume.restrict (Icc s 0)) (U s) Q hi hr ht
    (hU0 s ⟨le_rfl,hs.le⟩) hq hb
  have hw (t : ℝ) (y : M) : e.weight x n t y ≤ 1 :=
    (le_iSup (fun m => e.weight x m t y) n).trans_eq (e.supremum x t y)
  refine le_trans ?_ hfull
  exact add_le_add
    (lintegral_mono fun y => mul_le_of_le_one_left' (hw s y))
    (lintegral_mono fun t => lintegral_mono fun y => mul_le_of_le_one_left' (hw t y))

end RicciFlow.VolumeDichotomy
