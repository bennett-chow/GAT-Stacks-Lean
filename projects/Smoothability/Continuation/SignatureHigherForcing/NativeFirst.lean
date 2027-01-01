import Continuation.SignatureHigherForcing.Forcing
import Continuation.SignatureNativeInteriorH2.Resolvent

/-! First-order forcing for arbitrary completed H¹ tensor data on Euclidean model charts. -/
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

/-- Every native H¹ input gives a first-order Sobolev forcing for each rough resolvent
observation on every compactly contained Euclidean chart patch. -/
theorem exists_W12_rough_resolvent_chart_forcing (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (s : TensorH1Compl g 0 k) (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
    (Ω V : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt I a) '' K)
    (hV : IsCompact (closure (V : Set Eucl[ι]))) (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω) :
    let χ := extChartAt I a
    let ht : (V : Set Eucl[ι]) ⊆ χ.target := subset_closure.trans (hVΩ.trans (hΩ.trans
      (image_subset_iff.mpr (χ.mapsTo.mono_left (by
        simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))))
    let b := Module.finBasis ℝ Eucl[ι]
    let μ := b.addHaar
    let f := TensorH1ComplToTensorL2 g 0 k s
    let w := tensorL2ChartObservation g B a hK ha Ω hΩ (tensorResolventL2 g 0 k f)
    ∃ (D : Lp (Eucl[ι] →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : W1p μ V 2),
      HasWeakFDerivOn μ Ω w D ∧ ∀ φ : 𝓓(V, ℝ),
        (∫ y in (V : Set Eucl[ι]), ∑ i, chartTestFlux g a ht φ i y * D y (b i) ∂μ) =
          ∫ y in (V : Set Eucl[ι]), φ y * W1p.value F y ∂μ := by
  let f := TensorH1ComplToTensorL2 g 0 k s
  let T (Q : Tensor0SField ∞ k (I := I) (M := M)) : Eucl[ι] → ℝ :=
    tensorL2ChartObservation g Q a hK ha Ω hΩ (tensorResolventL2 g 0 k f)
  have hs : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (V : Set Eucl[ι]) ⊆ (extChartAt I a).target :=
    subset_closure.trans (hVΩ.trans (hΩ.trans (image_subset_iff.mpr
      ((extChartAt I a).mapsTo.mono_left hs))))
  let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    ∃ (D : Lp (Eucl[ι] →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : W1p μ V 2),
      HasWeakFDerivOn μ Ω (T B) D ∧ ∀ φ : 𝓓(V, ℝ),
        (∫ y in (V : Set Eucl[ι]), ∑ i, chartTestFlux g a ht φ i y *
          D y (Module.finBasis ℝ Eucl[ι] i) ∂μ) = ∫ y in (V : Set Eucl[ι]), φ y * W1p.value F y ∂μ
  let S [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (μ : Measure Eucl[ι])
      [μ.IsAddHaarMeasure] : Prop :=
    ∀ Q, ∃ w : Wkp μ V 2 2, Wkp.value 2 w =ᵐ[μ.restrict V] T Q
  obtain ⟨U₀, hU₀, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
  let U : Opens Eucl[ι] := ⟨U₀, hU₀⟩
  have hS : S (Module.finBasis ℝ Eucl[ι]).addHaar := by
    intro Q
    obtain ⟨w, hw⟩ := exists_W22_rough_resolvent_observation g Q f a hK ha Ω U V hΩ
      hU subset_closure hUΩ hV hVU
    exact ⟨w, by simpa only [Wkp.value_succ 1, Wkp.value_one] using hw⟩
  have hSb := (finBasisHaar_borel_iff @S).mpr hS
  change P (Module.finBasis ℝ Eucl[ι]).addHaar
  apply (finBasisHaar_borel_iff @P).mp
  let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
  let : BorelSpace Eucl[ι] := ⟨rfl⟩
  obtain ⟨_, _, hweak⟩ := exists_W1p_tensorL2ChartObservation_restriction g B a hK ha
    (fun _ _ => BoundarylessManifold.isInteriorPoint) V Ω (subset_closure.trans hVΩ) hΩ
  obtain ⟨u, hu, _, _⟩ := hweak s
  obtain ⟨D, F, hD, hF⟩ := exists_rough_resolvent_chart_energy_Wkp_forcing
    1 g B f a hK ha V Ω hΩ hV hVΩ ⟨u, by rw [Wkp.value_one u]; exact hu⟩ hSb
  exact ⟨D, F, hD, fun φ => by simpa only [Wkp.value_one] using hF φ⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
