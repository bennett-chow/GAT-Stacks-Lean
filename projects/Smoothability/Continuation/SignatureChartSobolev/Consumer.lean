import Continuation.SignatureChartSobolev.All
import Continuation.SignatureComponentTests.Components

/-! The actual completed two-tensor component on a smaller Sobolev patch. -/
noncomputable section
open Bundle MeasureTheory TopologicalSpace Set TauCeti DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M) (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (V Ω : Opens E)
    (hVΩ : V ≤ Ω) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (σ : Fin 2 → Fin (Module.finrank ℝ E)) (f : TensorL2 0 2 g) :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ w : W1p μ V 2, W1p.value w =ᵐ[μ.restrict V]
      tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 2 f) := by
  obtain ⟨D, hD⟩ := exists_weak_chartComponent_resolvent g a hK ha Ω hΩ σ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  obtain ⟨w, hw, _, _⟩ := Smoothability.exists_W1p_restriction_of_weakFDeriv hVΩ _ (D f) (hD f)
  exact ⟨w, hw⟩
