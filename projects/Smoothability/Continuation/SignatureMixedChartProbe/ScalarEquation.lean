import Continuation.SignatureMixedChartProbe.Mixed

/-! All three terms of the rough resolvent equation on scalar chart probes. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

/-- A single family of first-order coefficients works for the rough resolvent equation
on every compact scalar test in the chart and simultaneously for all native L² data. -/
theorem exists_rough_resolvent_scalar_chart_equation (g : SmoothRiemannianMetric I M)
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
      ∀ (f : TensorL2 0 k g) (φ : 𝓓(Ω, ℝ)),
        let κ := Smoothability.chartTestPullback a ht φ
        let R := tensorResolventL2 g 0 k f
        (∫ y, δ y * laplacian (LeviCivita g) g κ (χ.symm y) * V B R y ∂μ) +
          2 * (∑ j, ∫ y, δ y * lineDeriv ℝ φ y (b j) * V (N j) R y ∂μ) +
          (∫ y, δ y * φ y * V (roughLap0SField g B) R y ∂μ) =
          ∫ y, δ y * φ y * V B (R - f) y ∂μ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let χ := extChartAt I a
  have ht : (Ω : Set E) ⊆ χ.target := hΩ.trans (image_subset_iff.mpr
    (χ.mapsTo.mono_left (by
      simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))
  let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
  let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
  let V := fun F : Tensor0SField ∞ k (I := I) (M := M) =>
    tensorL2ChartObservation g F a hK ha Ω hΩ
  obtain ⟨N, hN⟩ := exists_chart_mixed_tensor_probes g B a hK ha Ω hΩ
  refine ⟨N, fun f φ => ?_⟩
  let R := tensorResolventL2 g 0 k f
  let κ := Smoothability.chartTestPullback a ht φ
  obtain ⟨hs, he⟩ := Smoothability.chartTestPullback_spec a ht φ
  have h := tensorResolventL2_scalar_test_decomposition g B a hK ha Ω hΩ f κ κ.contMDiff hs
  have hp (F : E → ℝ) : (∫ y, δ y * κ (χ.symm y) * F y ∂μ) =
      ∫ y, δ y * φ y * F y ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [show κ (χ.symm y) = φ y from he y hy]
  dsimp only at h ⊢
  rw [hN φ R, hp (V (roughLap0SField g B) R), hp (V B (R - f))] at h
  exact h

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
