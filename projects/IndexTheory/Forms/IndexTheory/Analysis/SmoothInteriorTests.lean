import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Smooth tests detect continuous functions on domains with dense interior -/
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {μ : Measure M} [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]

/-- A continuous scalar function on a domain with dense interior is determined by its
integrals against smooth functions compactly supported in that interior. -/
theorem ContinuousOn.eq_zero_of_smooth_interior_tests
    {K : Set M} {f : M → ℝ} (hf : ContinuousOn f K)
    (hK : K ⊆ closure (interior K))
    (htest : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ interior K → ∫ x, χ x * f x ∂μ = 0) : EqOn f 0 K := by
  have hc := hf.mono (interior_subset : interior K ⊆ K)
  have hae := isOpen_interior.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    (hc.locallyIntegrableOn isOpen_interior.measurableSet)
    (fun χ hχ hχc hχK => by simpa only [smul_eq_mul] using htest χ hχ hχc hχK)
  have he : EqOn f 0 (interior K) := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_interior.measurableSet).mpr hae)
    isOpen_interior hc continuousOn_const
  exact he.of_subset_closure hf continuousOn_const interior_subset hK
