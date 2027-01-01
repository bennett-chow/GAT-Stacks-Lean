import Continuation.SignatureComponentTests.All

/-! Simultaneous weak derivatives of all ordered rank-two components of an actual solution. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry Riemannian.Tensor
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff ENNReal Distributions
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable (g : SmoothRiemannianMetric I M) (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
  (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)

example [BoundarylessManifold I M] :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ G : (Fin 2 → Fin (Module.finrank ℝ E)) →
      TensorL2 0 2 g →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω), ∀ σ f,
        HasWeakFDerivOn μ Ω (tensorL2ChartComponent g a hK ha Ω hΩ σ (tensorResolventL2 g 0 2 f))
          (G σ f) := by
  choose G hG using fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
    exists_weak_chartComponent_resolvent g a hK ha Ω hΩ σ
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  exact ⟨G, hG⟩
