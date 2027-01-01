import Continuation.SignatureContinuousObservation.Gluing
import Continuation.SignatureHaarSobolev.Smooth
import Continuation.SignatureChartSobolev.Restriction

/-! Bounded-order Sobolev regularity of one chart observation gives a global continuous scalar. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry TauCeti Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For one smooth fixed probe, local H^m in the actual chart Haar measure with dim E < 2m
gives a continuous representative of the native global L² observation. This applies at
m = 3 in the four-dimensional model. -/
theorem exists_continuous_volumeObservation_of_local_Wkp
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
    ∃ f : C(M, ℝ), T u =ᵐ[riemannianVolumeMeasure I M g] f := by
  apply exists_continuous_volumeObservation_of_chartObservation g B T hT u
  intro a K hK ha Ω V hΩ hV hVΩ
  let o : E → ℝ := tensorL2ChartObservation g B a hK ha Ω hΩ u
  let P [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] : Prop :=
    ∃ f : E → ℝ, ContinuousOn f V ∧ o =ᵐ[μ.restrict V] f
  apply (finBasisHaar_borel_iff @P).mpr
  obtain ⟨w, hw⟩ := hreg a K hK ha Ω V hΩ hV hVΩ
  have he := ae_restrict_eq_of_addHaar
    (Module.finBasis ℝ E).addHaar (volume : Measure E) (V : Set E)
  obtain ⟨z, hz⟩ := exists_Wkp_value_ae_eq_of_addHaar (volume : Measure E) m w
  obtain ⟨f, hf, hfz⟩ := Wkp.exists_continuousOn_ae_eq hm z
  refine ⟨f, hf, ?_⟩
  rw [he] at hw ⊢
  exact (hz.trans hw).symm.trans hfz

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
