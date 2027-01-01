import Continuation.SignatureChartSobolev.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-! Local Sobolev representatives in every order for observations of the original smooth core. -/
noncomputable section
open Set Filter Bundle TopologicalSpace MeasureTheory TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped ContDiff Manifold Distributions Topology

namespace Smoothability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A function smooth on Ω gives an actual Sobolev representative of every integer order
on each relatively compact open V inside Ω. -/
theorem exists_Wkp_value_ae_eq_of_contDiffOn_local (μ : Measure E) [μ.IsAddHaarMeasure]
    {V Ω : Opens E} {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) (m : ℕ) :
    ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V] f := by
  obtain ⟨ψ, hψ, hψc, hψΩ, he⟩ := hf.exists_contDiff_eventuallyEq_on_isCompact hV Ω.isOpen hVΩ
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψΩ⟩
  let w := Wkp.ofTestFunctionₗ (mu := μ) (p := 2) m φ
  have h : V ≤ Ω := subset_closure.trans hVΩ
  refine ⟨Wkp.restrictL h m w, (Wkp.value_restrictL_ae h m w).trans ?_⟩
  have hphi : Wkp.value m w =ᵐ[μ.restrict Ω] ψ := by
    rw [show Wkp.value m w = testFunctionLp 2 φ from Wkp.value_ofTestFunctionₗ m φ]
    exact testFunctionLp_apply_ae 2 φ
  have hphiV : Wkp.value m w =ᵐ[μ.restrict V] ψ := ae_restrict_of_ae_restrict_of_subset h hphi
  refine hphiV.trans ?_
  exact ae_restrict_of_forall_mem V.isOpen.measurableSet fun y hy =>
    (he y (subset_closure hy)).self_of_nhds

end Smoothability

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- In every Sobolev order the genuine chart observation of a smooth-core tensor agrees
almost everywhere with a Sobolev function on any compactly contained open. -/
theorem exists_Wkp_smoothCcTensor_chartObservation (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (S : SmoothCcTensor g 0 k)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω V : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) (m : ℕ) :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ (S : TensorL2 0 k g) := by
  let χ := extChartAt I a
  let f : E → ℝ := smoothTensorObservation g B ⟨S⟩ ∘ χ.symm
  let t : E → ℝ := tensorL2ChartObservation g B a hK ha Ω hΩ (S : TensorL2 0 k g)
  have hs : K ⊆ χ.source := by
    simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr (χ.mapsTo.mono_left hs))
  have hf : ContDiffOn ℝ ∞ f Ω := by
    intro y hy
    have hyt : y ∈ interior χ.target :=
      mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ω.isOpen.mem_nhds hy) ht)
    exact (Smoothability.contDiffAt_scalar_comp_inverse_chart a _
      (contMDiff_smoothTensorObservation g B ⟨S⟩) y hyt).contDiffWithinAt
  let P [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] : Prop :=
    t =ᵐ[μ.restrict Ω] f
  have hP : P (Module.finBasis ℝ E).addHaar := (Smoothability.finBasisHaar_borel_iff @P).mp
    (tensorL2ChartObservation_coe g B a hK ha Ω hΩ S)
  have he : t =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω] f := hP
  obtain ⟨z, hz⟩ := Smoothability.exists_Wkp_value_ae_eq_of_contDiffOn_local
    (Module.finBasis ℝ E).addHaar hf hV hVΩ m
  exact ⟨z, hz.trans (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) he.symm)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
