import Continuation.SignatureRoughTestDecomposition.All

/-! The three weighted product terms on any smooth core solution. -/
noncomputable section
open Bundle Set Filter TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Distributions


open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (A : Tensor0SField ∞ k (I := I) (M := M))
    (κ : M → ℝ) (hκ : ContMDiff I 𝓘(ℝ) ∞ κ)
    (hs : tsupport κ ⊆ (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let μ := (Module.finBasis ℝ E).addHaar.restrict Ω
    let δ := fun y => TauCeti.chartVolumeDensity (I := I) a (χ.symm y)
    let f := SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))
    let R := SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k A)
    let V := fun F => tensorL2ChartObservation g F a hK ha Ω hΩ
    let N := metricCovariantAlong g B ⟨gradientFun g κ, gradientFun_smooth g hκ⟩
    (∫ y, δ y * laplacian (LeviCivita g) g κ (χ.symm y) * V B R y ∂μ) +
      2 * inner ℝ R (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k N)) +
      (∫ y, δ y * κ (χ.symm y) * V (roughLap0SField g B) R y ∂μ) =
      ∫ y, δ y * κ (χ.symm y) * V B (R - f) y ∂μ := by
  have h := tensorResolventL2_scalar_test_decomposition g B a hK ha Ω hΩ
    (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (A - roughLap0SField g A))) κ hκ hs
  dsimp only at h ⊢
  simpa only [tensorResolventL2_smooth_sub_roughLap] using h
