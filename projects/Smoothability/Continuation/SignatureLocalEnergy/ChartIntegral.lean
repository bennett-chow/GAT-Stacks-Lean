import Continuation.SignatureLocalEnergy.ChartMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Real integral comparisons in the original metric chart for nonnegative energies. -/
noncomputable section
open Bundle TauCeti MeasureTheory Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The same constants compare the ordinary integrals of all nonnegative continuous
functions over all measurable subsets of one compact chart patch. -/
theorem exists_compact_chart_integral_comparison (g : SmoothRiemannianMetric I M) (a : M)
    {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ U ⊆ K, MeasurableSet U → ∀ f : M → ℝ, Continuous f →
      (∀ x, 0 ≤ f x) →
      let z := ∫ y in (extChartAt I a) '' U, f ((extChartAt I a).symm y)
        ∂(Module.finBasis ℝ E).addHaar
      m * z ≤ ∫ x in U, f x ∂riemannianVolumeMeasure I M g ∧
        (∫ x in U, f x ∂riemannianVolumeMeasure I M g) ≤ B * z := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨m, B, hm, hB, hb⟩ := exists_compact_chart_lintegral_comparison g a hK hKa
  refine ⟨m, B, hm, hB, fun U hUK hU f hf hpos => ?_⟩
  let χ := extChartAt I a
  have hsrc : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using hKa
  have hK' := hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hsrc)
  have htar : χ '' K ⊆ χ.target := Set.image_subset_iff.mpr (χ.mapsTo.mono_left hsrc)
  have hiM : IntegrableOn f U (riemannianVolumeMeasure I M g) :=
    (hf.continuousOn.integrableOn_compact hK).mono_set hUK
  have hiE : IntegrableOn (fun y => f (χ.symm y)) (χ '' U) (Module.finBasis ℝ E).addHaar :=
    let h := (hf.comp_continuousOn (continuousOn_extChartAt_symm (I := I) a)).mono htar
    (h.integrableOn_compact hK').mono_set (Set.image_mono hUK)
  have h := hb U hUK hU (fun x => ENNReal.ofReal (f x))
  dsimp only at h ⊢
  have he := ofReal_integral_eq_lintegral_ofReal hiE (Filter.Eventually.of_forall
    (fun y => hpos (χ.symm y)))
  have hm' := ofReal_integral_eq_lintegral_ofReal hiM (Filter.Eventually.of_forall hpos)
  rw [← he, ← hm', ← ENNReal.ofReal_mul hm.le, ← ENNReal.ofReal_mul hB] at h
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (integral_nonneg hpos)).mp h.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB
      (integral_nonneg fun y => hpos (χ.symm y)))).mp h.2⟩

end DifferentialGeometry.Integral.Measure
