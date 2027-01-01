import Continuation.SignatureSmoothTensorRepresentation.ChartCover
import Continuation.SignatureSmoothGluing.Gluing
import Continuation.SignatureChartSobolev.Restriction
import Continuation.SignatureAlternatingL2.FormRange

/-! Smooth realization of alternating tensors from their original local scalar observations. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

/-- An element of the true alternating range whose covariant observations admit smooth
representatives on compactly contained patches comes from a smooth form on the manifold. -/
theorem exists_smoothForm_of_all_local_smooth_observations (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : (tensorL2AlternatingProjection g k).range)
    (hreg : ∀ (a : M) (K : Set M) (hK : IsCompact K)
      (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
      (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K), IsCompact (closure (V : Set E)) →
      closure (V : Set E) ⊆ Ω → ∀ Q : Tensor0SField ∞ k (I := I) (M := M),
      ∃ s : E → ℝ, ContDiffOn ℝ ∞ s V ∧
        (tensorL2ChartObservation g Q a hK ha Ω hΩ (u : TensorL2 0 k g) : E → ℝ)
          =ᵐ[(Module.finBasis ℝ E).addHaar.restrict V] s) :
    ∃ α : DifferentialForm I M k, smoothFormToAlternatingL2 g k α = u := by
  have hlocal := exists_local_test_representative_of_all_local_smooth_observations g
    (u : TensorL2 0 k g) (fun a K hK ha Ω V hΩ hV hVΩ Q => by
      let v : E → ℝ := tensorL2ChartObservation g Q a hK ha Ω hΩ (u : TensorL2 0 k g)
      let P [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] : Prop :=
        ∃ s : E → ℝ, ContDiffOn ℝ ∞ s V ∧ v =ᵐ[μ.restrict V] s
      exact (finBasisHaar_borel_iff @P).mpr (hreg a K hK ha Ω V hΩ hV hVΩ Q))
  obtain ⟨A, hA⟩ := exists_smoothTensor_of_local_pairing g (u : TensorL2 0 k g) hlocal
  let S := smoothCovariantFieldToTensor g k A
  have hS : (S : TensorL2 0 k g) = (u : TensorL2 0 k g) := hA
  refine ⟨smoothTensorAlternatingForm g S, Subtype.ext ?_⟩
  change (smoothFormToTensor g (smoothTensorAlternatingForm g S) : TensorL2 0 k g) = _
  rw [smoothFormToTensor_smoothTensorAlternatingForm, ← tensorL2AlternatingProjection_coe, hS]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g k v

end IndexTheory.Analysis
