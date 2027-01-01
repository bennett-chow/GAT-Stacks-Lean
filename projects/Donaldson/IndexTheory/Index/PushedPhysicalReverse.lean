import IndexTheory.Index.HermitianSectionChartL2
import Mathlib.Tactic.Linter

/-!
# P6: the physical L² norm of a chart-supported map is bounded by its chart L² norm

The reverse of Codex's `HermitianSectionChartL2.exists_pushed_eLpNorm_le`: for a compact set `K`
inside the source of the chart at `a`, one constant `C` bounds the Riemannian L² norm of every
smooth map supported in `K` by the Euclidean L² norm of its chart pullback. It uses DG's
`eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset`, the density
comparison in the other direction.
-/
noncomputable section
namespace IndexTheory.Index.PushedPhysicalReverse
open Bundle Filter Function MeasureTheory Set
open IndexTheory.Index HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P6.** One constant bounds the physical L² norm of every smooth map supported in `K` by the
Euclidean L² norm of its chart pullback. -/
theorem exists_eLpNorm_le_pushed [SecondCountableTopology F] [T2Space M] [CompactSpace M]
    [SigmaCompactSpace M] [IsManifold I ∞ M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) {K : Set M}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : M → F),
      ContMDiff I 𝓘(ℝ, F) ∞ u → tsupport u ⊆ K →
      eLpNorm u 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm (pushed I a u) 2 volume := by
  obtain ⟨C, hC, hb⟩ :=
    eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform_of_subset
      (I := I) g a hK hKa (p := 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu huK
  have hpm := (pushed_memLp I a hK hKa huK hu).aestronglyMeasurable
  have hus : tsupport (fun x => ‖u x‖) ⊆ K :=
    (tsupport_comp_subset (g := fun v : F => ‖v‖) (by simp) u).trans huK
  have hbound := hb hu.continuous.norm.measurable hus
  rw [← pushed_norm I a u] at hbound
  have hs : support (pushed I a u) ⊆ chartTargetEuclid (I := I) a := by
    intro y hy
    by_contra hn
    exact hy (pushed_apply_of_notMem I a u hn)
  rw [eLpNorm_norm _ hpm.restrict,
    eLpNorm_restrict_eq_of_support_subset hpm hs] at hbound
  rw [eLpNorm_norm _ hu.continuous.aestronglyMeasurable] at hbound
  exact hbound

end IndexTheory.Index.PushedPhysicalReverse
#lint- only unusedArguments simpNF checkType synTaut
