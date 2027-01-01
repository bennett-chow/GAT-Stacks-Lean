import Continuation.SignatureChartMixedForcing.Density

/-! Metric density times a native tensor H¹ observation has actual L² mixed forcing. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 TauCeti
open scoped Manifold ContDiff Topology Distributions
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The original completed covariant tensor observation yields one scalar L² forcing on the
smaller patch for each H¹ input and direction. All compact tests use that same forcing. -/
theorem exists_tensorObservation_chartDensity_forcing
    (g : SmoothRiemannianMetric I M) {k : ℕ} (N : Tensor0SField ∞ k (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (V Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    {L : Set E} (hL : IsCompact L) (hVL : (V : Set E) ⊆ L) (hLΩ : L ⊆ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ E).addHaar
    let J := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    let T := (tensorL2ChartObservation g N a hK ha Ω hΩ).comp (TensorH1ComplToTensorL2 g 0 k)
    ∃ G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω),
      (∀ s, HasWeakFDerivOn μ Ω (T s) (G s)) ∧
      ∀ (s : TensorH1Compl g 0 k) (v : E), ∃ F : Lp ℝ 2 (μ.restrict V),
        (F =ᵐ[μ.restrict V] fun y => J y * G s y v + fderiv ℝ J y v * T s y) ∧
        HasWeakLineDerivOn μ V (fun y => J y * T s y) F v ∧
        ∀ φ : 𝓓(V, ℝ), (∫ y in (V : Set E), J y * fderiv ℝ (φ : E → ℝ) y v * T s y ∂μ) =
          -(∫ y in (V : Set E), φ y * F y ∂μ) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hsrc : K ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have ht : (Ω : Set E) ⊆ (extChartAt I a).target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hΩ hy
    exact (extChartAt I a).map_source (hsrc hx)
  obtain ⟨G, _, hG, _⟩ := exists_weak_first_tensorL2ChartObservation g N a hK ha Ω hΩ hi
  refine ⟨G, hG, fun s v => ?_⟩
  exact (exists_chartDensity_weak_forcing g a ht hL hVL hLΩ v _ (G s) (hG s)).2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
