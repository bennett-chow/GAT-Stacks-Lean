import IndexTheory.Index.PushedPhysicalEnergy4
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.SupportedChartIndicator4
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart HermitianSectionChartL2
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]

/-- The genuine chart zero extension is exactly the indicator of the actual
support-containing image. No chart transport or support claim is assumed. -/
theorem norm_pushed_eq_image_indicator (a : M) {K : Set M}
    (hKa : K ⊆ (chartAt H a).source) (u : M → F) (hu : tsupport u ⊆ K)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ‖pushed I a u y‖ = ((fun x => toEuclidean (extChartAt I a x)) '' K).indicator
      (fun z => ‖u ((extChartAt I a).symm (toEuclidean.symm z))‖) y := by
  classical
  by_cases hy : y∈(fun x => toEuclidean (extChartAt I a x)) '' K
  · rw [Set.indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    rw [pushed_apply_of_mem I a u (show toEuclidean (extChartAt I a x) ∈
      chartTargetEuclid (I := I) a from ⟨extChartAt I a x,
        (extChartAt I a).map_source (by simpa only [extChartAt_source] using hKa hx),rfl⟩)]
  · have hz : pushed I a u y=0 := by
      have hn : y∉Function.support (pushed I a u) :=
        fun h => hy (pushed_support_subset I a hu h)
      simpa only [Function.mem_support,not_not] using hn
    rw [hz,norm_zero,Set.indicator_of_notMem hy]

end IndexTheory.Index.SupportedChartIndicator4
#print axioms IndexTheory.Index.SupportedChartIndicator4.norm_pushed_eq_image_indicator
#lint- only unusedArguments simpNF synTaut
