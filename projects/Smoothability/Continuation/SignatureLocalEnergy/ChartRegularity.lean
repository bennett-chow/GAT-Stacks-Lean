import Smoothability.Analysis.LpTwoNormIntegral
import Smoothability.Topology.InteriorChartDerivative
import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Smooth scalar values and derivatives on compact interior coordinate patches. -/
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffAt_scalar_comp_inverse_chart {n : WithTop ℕ∞} [ENat.LEInfty n]
    (a : M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) n f) (y : E)
    (hy : y ∈ interior (extChartAt I a).target) : ContDiffAt ℝ n (f ∘ (extChartAt I a).symm) y := by
  have hinv := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y
    (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  exact ((hf _).comp y (hinv.of_le ENat.LEInfty.out)).contDiffAt

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- A smooth scalar and its genuine chart derivative are in L² over the coordinate image of
each compact subset of the chart consisting of interior points. -/
theorem memLp_two_scalar_comp_inverse_chart [FiniteDimensional ℝ E]
    (a : M) {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    let χ := extChartAt I a
    let μ := (Module.finBasis ℝ E).addHaar.restrict (χ '' K)
    MemLp (f ∘ χ.symm) 2 μ ∧ MemLp (fderiv ℝ (f ∘ χ.symm)) 2 μ := by
  let χ := extChartAt I a
  have hs : K ⊆ χ.source := by simpa only [χ, extChartAt_source] using ha
  have hc : IsCompact (χ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hs)
  have hd (y : E) (hy : y ∈ χ '' K) : ContDiffAt ℝ ∞ (f ∘ χ.symm) y := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact contDiffAt_scalar_comp_inverse_chart a f hf _ ((I.isInteriorPoint_iff_of_mem_atlas
      (n := 1) one_ne_zero (chart_mem_atlas H a) (ha hx)).mp (hi x hx))
  have hv : ContinuousOn (f ∘ χ.symm) (χ '' K) :=
    fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ (f ∘ χ.symm)) (χ '' K) :=
    fun y hy => ((hd y hy).continuousAt_fderiv (by simp)).continuousWithinAt
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (hv.aestronglyMeasurable hc.isClosed.measurableSet)).mpr
    exact (hv.norm.pow 2).integrableOn_compact hc
  · apply (memLp_two_iff_integrable_sq_norm (hD.aestronglyMeasurable hc.isClosed.measurableSet)).mpr
    exact (hD.norm.pow 2).integrableOn_compact hc

end Smoothability
