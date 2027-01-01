import Continuation.SignatureHigherForcing.All

/-! The actual ordered component with variational H¹ forcing. -/
noncomputable section
open Bundle MeasureTheory Filter Set TopologicalSpace TauCeti DifferentialGeometry Smoothability
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Distributions
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) {k : ℕ}
    (σ : Fin k → Fin (Module.finrank ℝ Eucl[ι])) (s : TensorH1Compl g 0 k) (a : M)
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
    let w := tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 k f)
    ∃ (D : Lp (Eucl[ι] →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : W1p μ V 2),
      HasWeakFDerivOn μ Ω w D ∧ ∀ φ : 𝓓(V, ℝ),
        (∫ y in (V : Set Eucl[ι]), ∑ i, chartTestFlux g a ht φ i y * D y (b i) ∂μ) =
          ∫ y in (V : Set Eucl[ι]), φ y * W1p.value F y ∂μ := by
  obtain ⟨B, hB⟩ : ∃ B : Tensor0SField ∞ k (I := I) (M := M),
      tensorL2ChartObservation g B a hK ha Ω hΩ = tensorL2ChartComponent g a hK ha Ω hΩ σ :=
    ⟨_, rfl⟩
  obtain ⟨D, F, hD, hF⟩ := exists_W12_rough_resolvent_chart_forcing g B s a hK ha Ω V hΩ hV hVΩ
  exact ⟨D, F, by simpa only [hB] using hD, hF⟩
