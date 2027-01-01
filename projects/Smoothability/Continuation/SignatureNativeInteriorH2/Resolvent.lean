import Continuation.SignatureChartEllipticity.Interior
import Continuation.SignatureChartSobolev.Restriction
import Continuation.SignatureLocalRoughEquation.Energy
import Continuation.SignatureComponentTests.Components

/-! Interior H² regularity of the original rough tensor resolvent with arbitrary L² forcing. -/
noncomputable section
open Bundle MeasureTheory Filter Set TopologicalSpace TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Distributions
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Every observation of the original rough resolvent against a smooth covariant field
has a second-order Sobolev representative on each compactly nested open chart patch. -/
theorem exists_W22_rough_resolvent_observation (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (f : TensorL2 0 k g) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω U V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    {L : Set Eucl[ι]} (hL : IsCompact L) (hUL : (U : Set Eucl[ι]) ⊆ L) (hLΩ : L ⊆ Ω)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVU : closure (V : Set Eucl[ι]) ⊆ U) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ (tensorResolventL2 g 0 k f) := by
  let v : Eucl[ι] → ℝ := tensorL2ChartObservation g B a hK ha Ω hΩ (tensorResolventL2 g 0 k f)
  have hsrc : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a).target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hΩ hy
    exact (extChartAt I a).map_source (hsrc hx)
  have hUΩ : U ≤ Ω := hUL.trans hLΩ
  have hVU' : V ≤ U := subset_closure.trans hVU
  let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    ∃ (u : W1p μ U 2) (F : Lp ℝ 2 (μ.restrict U)) (D : Eucl[ι] → Eucl[ι] →L[ℝ] ℝ),
      (W1p.value u =ᵐ[μ.restrict U] v) ∧ HasWeakFDerivOn μ U (W1p.value u) D ∧
      ∀ φ : 𝓓(U, ℝ), (∫ y in (U : Set Eucl[ι]), ∑ i, chartTestFlux g a
        (fun _ hy => ht (hUΩ hy)) φ i y * D y (Module.finBasis ℝ Eucl[ι] i) ∂μ) =
        ∫ y in (U : Set Eucl[ι]), F y * φ y ∂μ
  have hP : P (Module.finBasis ℝ Eucl[ι]).addHaar := (finBasisHaar_borel_iff @P).mp (by
    let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
    let : BorelSpace Eucl[ι] := ⟨rfl⟩
    obtain ⟨D, F, hD, hf, _⟩ := exists_rough_resolvent_chart_energy g B f a hK ha U Ω hΩ hL hUL hLΩ
    obtain ⟨w, hw, hwD, _⟩ := exists_W1p_restriction_of_weakFDeriv hUΩ _ D hD
    refine ⟨w, F, D, hw, hwD, fun φ => (hf φ).trans ?_⟩
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => mul_comm _ _)
  obtain ⟨w, F, D, hw, hD, heq⟩ := hP
  obtain ⟨z, hz⟩ := exists_chartH2_of_metric_test_equation g a ht hUL hLΩ hVU
    (Module.finBasis ℝ Eucl[ι]).addHaar w F D hL hV hD heq
  refine ⟨z, ?_⟩
  rw [hz]
  exact (W1p.value_restrictL_ae hVU' w).trans
    (hw.filter_mono (ae_mono (Measure.restrict_mono_set _ hVU')))

/-- Every ordered component, in every tensor degree, has a native local H² representative. -/
theorem exists_W22_rough_resolvent_component (g : SmoothRiemannianMetric I M) {k : ℕ}
    (σ : Fin k → Fin (Module.finrank ℝ Eucl[ι])) (f : TensorL2 0 k g) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω U V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    {L : Set Eucl[ι]} (hL : IsCompact L) (hUL : (U : Set Eucl[ι]) ⊆ L) (hLΩ : L ⊆ Ω)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVU : closure (V : Set Eucl[ι]) ⊆ U) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    ∃ z : Wkp μ V 2 2, W1p.value (Wkp.lowerOrder 1 z) =ᵐ[μ.restrict V]
      tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 k f) := by
  obtain ⟨B, hB⟩ : ∃ B : Tensor0SField ∞ k (I := I) (M := M),
      tensorL2ChartObservation g B a hK ha Ω hΩ = tensorL2ChartComponent g a hK ha Ω hΩ σ :=
    ⟨_, rfl⟩
  rw [← hB]
  exact exists_W22_rough_resolvent_observation g B f a hK ha Ω U V hΩ hL hUL hLΩ hV hVU

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
