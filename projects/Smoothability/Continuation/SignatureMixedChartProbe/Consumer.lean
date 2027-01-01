import Continuation.SignatureMixedChartProbe.All

/-! One fixed family tests every original smooth shifted source. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions BigOperators

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr
      (χ.mapsTo.mono_left (by
        simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))
    let b := Module.finBasis ℝ E
    let μ := b.addHaar.restrict Ω
    let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
    let V := fun F : Tensor0SField ∞ k (I := I) (M := M) =>
      tensorL2ChartObservation g F a hK ha Ω hΩ
    ∃ N : Fin (Module.finrank ℝ E) → Tensor0SField ∞ k (I := I) (M := M),
      ∀ (A : Tensor0SField ∞ k (I := I) (M := M)) (φ : 𝓓(Ω, ℝ)),
        let κ := Smoothability.chartTestPullback a ht φ
        let R := SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k A)
        let f := SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))
        (∫ y, δ y * laplacian (LeviCivita g) g κ (χ.symm y) * V B R y ∂μ) +
          2 * (∑ j, ∫ y, δ y * lineDeriv ℝ φ y (b j) * V (N j) R y ∂μ) +
          (∫ y, δ y * φ y * V (roughLap0SField g B) R y ∂μ) =
          ∫ y, δ y * φ y * V B (R - f) y ∂μ := by
  obtain ⟨N, hN⟩ := exists_rough_resolvent_scalar_chart_equation g B a hK ha Ω hΩ
  refine ⟨N, fun A φ => ?_⟩
  have he := hN (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))) φ
  dsimp only at he ⊢
  simpa only [tensorResolventL2_smooth_sub_roughLap] using he
