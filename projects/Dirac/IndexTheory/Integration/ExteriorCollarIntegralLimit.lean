import IndexTheory.Topology.ExteriorCollarTruncation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrals along the actual coordinate exhaustion -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace IndexTheory
variable {M L F : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace L] [CompactSpace L]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set M}

/-- Once integrability is proved, the actual collar truncations converge to the
whole-space integral. This conclusion uses their proved compactness, monotonicity
and exhaustion, with no convergence premise. -/
theorem tendsto_integral_exteriorCollarTruncation
    (hK : IsCompact K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (μ : Measure M) {f : M → F} (hf : Integrable f μ) :
    Tendsto (fun R : ℝ => ∫ x in exteriorCollarTruncation e R, f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  have h := tendsto_setIntegral_of_monotone
    (fun R => (isCompact_exteriorCollarTruncation hK e R).isClosed.measurableSet)
    (monotone_exteriorCollarTruncation e)
    (show IntegrableOn f (⋃ R : ℝ, exteriorCollarTruncation e R) μ by
      simpa only [iUnion_exteriorCollarTruncation, integrableOn_univ] using hf)
  simpa only [iUnion_exteriorCollarTruncation, setIntegral_univ] using h

end IndexTheory
