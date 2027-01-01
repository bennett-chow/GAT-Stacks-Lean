import Continuation.SignatureLocalRoughEquation.All
import Continuation.SignatureComponentTests.Components

/-! An actual ordered tensor component solves the forced scalar energy equation. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory Smoothability TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology Distributions BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M)
    {k : ℕ} (σ : Fin k → Fin (Module.finrank ℝ E)) (f : TensorL2 0 k g)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (V Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) {L : Set E}
    (hL : IsCompact L) (hVL : (V : Set E) ⊆ L) (hLΩ : L ⊆ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let χ := extChartAt I a
    let ht : (V : Set E) ⊆ χ.target := hVL.trans (hLΩ.trans (hΩ.trans (image_subset_iff.mpr
      (χ.mapsTo.mono_left (by
        simpa only [χ, extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha)))))
    let b := Module.finBasis ℝ E
    let μ := b.addHaar
    let R := tensorResolventL2 g 0 k f
    let w := tensorL2ChartComponent g a hK ha Ω hΩ σ R
    ∃ (D : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) (F : Lp ℝ 2 (μ.restrict V)),
      HasWeakFDerivOn μ Ω w D ∧
      (∀ φ : 𝓓(V, ℝ), (∫ y in (V : Set E), ∑ i, chartTestFlux g a ht φ i y * D y (b i) ∂μ) =
        ∫ y in (V : Set E), φ y * F y ∂μ) := by
  obtain ⟨B, hB⟩ : ∃ B : Tensor0SField ∞ k (I := I) (M := M),
      tensorL2ChartObservation g B a hK ha Ω hΩ = tensorL2ChartComponent g a hK ha Ω hΩ σ :=
    ⟨_, rfl⟩
  obtain ⟨D, F, hD, hF, _⟩ := exists_rough_resolvent_chart_energy g B f a hK ha V Ω hΩ hL hVL hLΩ
  refine ⟨D, F, ?_, hF⟩
  simpa only [hB] using hD
