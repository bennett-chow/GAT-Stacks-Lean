import Continuation.SignatureContinuousObservation.All

/-! The continuous realization of the global observation is unique for the original volume. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry TauCeti Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example
    (m : ℕ) (hm : Module.finrank ℝ E < 2 * m) (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (T : TensorL2 0 k g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hT : ∀ A : SmoothCcTensor g 0 k,
      T (A : TensorL2 0 k g) =ᵐ[riemannianVolumeMeasure I M g] smoothTensorObservation g B ⟨A⟩)
    (u : TensorL2 0 k g)
    (hreg : ∀ (a : M) (K : Set M) (hK : IsCompact K)
      (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
      (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K), IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → ∃ w : Wkp (Module.finBasis ℝ E).addHaar V 2 m,
        Wkp.value m w =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V]
          tensorL2ChartObservation g B a hK ha Ω hΩ u) :
    ∃! f : C(M, ℝ), T u =ᵐ[riemannianVolumeMeasure I M g] f := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨q, hq⟩ := exists_continuous_volumeObservation_of_local_Wkp m hm g B T hT u hreg
  refine ⟨q, hq, fun z hz => ?_⟩
  apply ContinuousMap.coe_injective
  exact (z.continuous.ae_eq_iff_eq μ q.continuous).mp (hz.symm.trans hq)
