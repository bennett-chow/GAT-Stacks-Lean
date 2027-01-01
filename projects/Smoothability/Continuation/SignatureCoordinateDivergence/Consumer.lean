import Continuation.SignatureCoordinateDivergence.All
import Continuation.SignatureComponentTests.Components

/-! Weak divergence tested against an actual component of the rough solution. -/
noncomputable section
open Bundle Filter Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open DifferentialGeometry.Geometry.Connection TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Distributions
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example [CompactSpace M] [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (ht : (Ω : Set E) ⊆ (extChartAt I a).target)
    (σ : Fin k → Fin (Module.finrank ℝ E)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let b := Module.finBasis ℝ E
    let χ := extChartAt I a
    ∃ G : TensorL2 0 k g →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (b.addHaar.restrict Ω),
      ∀ (f : TensorL2 0 k g) (φ : 𝓓(Ω, ℝ)),
        (∫ y in (Ω : Set E), chartVolumeDensity (I := I) a (χ.symm y) *
          laplacian (LeviCivita g) g (chartTestPullback a ht φ) (χ.symm y) *
          tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 k f) y ∂b.addHaar) =
          -(∫ y in (Ω : Set E), ∑ i, chartTestFlux g a ht φ i y * G f y (b i) ∂b.addHaar) := by
  obtain ⟨G, hG⟩ := exists_weak_chartComponent_resolvent g a hK ha Ω hΩ σ
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  exact ⟨G, fun f φ => integral_chartTestPullback_laplacian_mul_eq_neg g a ht φ (hG f)⟩
