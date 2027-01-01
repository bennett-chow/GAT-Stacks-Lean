import Continuation.SignatureHigherInterior.Regularity
import Continuation.SignatureHigherForcing.Forcing
import Continuation.SignatureChartSobolev.Restriction

/-! The local Sobolev induction step for actual rough tensor resolvent observations. -/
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

/-- Local regularity of the forcing observation through order m and of all solution
observations through order m + 1 gives order m + 2 for the original solution observation. -/
theorem exists_Wkp_rough_resolvent_observation (m : ℕ) (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (f : TensorL2 0 k g) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω U V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    (hU : IsCompact (closure (U : Set Eucl[ι]))) (hUΩ : closure (U : Set Eucl[ι]) ⊆ Ω)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVU : closure (V : Set Eucl[ι]) ⊆ U) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let T := fun Q : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    let R := tensorResolventL2 g 0 k f
    (∃ w : Wkp μ U 2 m, Wkp.value m w =ᵐ[μ.restrict U] T B f) →
    (∀ Q, ∃ w : Wkp μ U 2 (m + 1), Wkp.value (m + 1) w =ᵐ[μ.restrict U] T Q R) →
    ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V] T B R := by
  let R := tensorResolventL2 g 0 k f
  let v := fun (Q : Tensor0SField ∞ k (I := I) (M := M)) (s : TensorL2 0 k g) (y : Eucl[ι]) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ s y
  have hsrc : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a).target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hΩ hy
    exact (extChartAt I a).map_source (hsrc hx)
  have hUΩ' : U ≤ Ω := subset_closure.trans hUΩ
  have hVU' : V ≤ U := subset_closure.trans hVU
  let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    (∃ w : Wkp μ U 2 m, Wkp.value m w =ᵐ[μ.restrict U] v B f) →
    (∀ Q, ∃ w : Wkp μ U 2 (m + 1), Wkp.value (m + 1) w =ᵐ[μ.restrict U] v Q R) →
    ∃ (u : W1p μ U 2) (F : Wkp μ U 2 m) (D : Eucl[ι] → Eucl[ι] →L[ℝ] ℝ),
      (W1p.value u =ᵐ[μ.restrict U] v B R) ∧ HasWeakFDerivOn μ U (W1p.value u) D ∧
      ∀ φ : 𝓓(U, ℝ), (∫ y in (U : Set Eucl[ι]), ∑ i, chartTestFlux g a
        (fun _ hy => ht (hUΩ' hy)) φ i y * D y (Module.finBasis ℝ Eucl[ι] i) ∂μ) =
        ∫ y in (U : Set Eucl[ι]), Wkp.value m F y * φ y ∂μ
  have hP : P (Module.finBasis ℝ Eucl[ι]).addHaar := (finBasisHaar_borel_iff @P).mp (by
    let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
    let : BorelSpace Eucl[ι] := ⟨rfl⟩
    intro hf hu
    obtain ⟨D, F, hD, he⟩ := exists_rough_resolvent_chart_energy_Wkp_forcing m g B f a hK ha
      U Ω hΩ hU hUΩ hf hu
    obtain ⟨w, hw, hwD, _⟩ := exists_W1p_restriction_of_weakFDeriv hUΩ' _ D hD
    refine ⟨w, F, D, hw, hwD, fun φ => (he φ).trans ?_⟩
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => mul_comm _ _)
  dsimp only
  intro hf hu
  obtain ⟨w, F, D, hw, hD, he⟩ := hP hf hu
  obtain ⟨z, hz⟩ := exists_chartHigher_of_metric_test_equation m g a ht subset_closure hUΩ hVU
    (Module.finBasis ℝ Eucl[ι]).addHaar w F D hU hV hD he
  refine ⟨z, ?_⟩
  rw [hz]
  exact (W1p.value_restrictL_ae hVU' w).trans
    (hw.filter_mono (ae_mono (Measure.restrict_mono_set _ hVU')))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
