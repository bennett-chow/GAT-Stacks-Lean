import Continuation.SignatureChartMixedForcing.All
import Continuation.SignatureHodgeRoughDomain.Domain

/-! The finite weighted divergence for an actual native rough solution. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory Smoothability DifferentialGeometry
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 TauCeti
open scoped Manifold ContDiff Topology Distributions
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example
    (g : SmoothRiemannianMetric I M) {k : ℕ} {ι : Type*} [Fintype ι]
    (N : ι → Tensor0SField ∞ k (I := I) (M := M)) (v : ι → E) (f : TensorL2 0 k g)
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (V Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    {L : Set E} (hL : IsCompact L) (hVL : (V : Set E) ⊆ L) (hLΩ : L ⊆ Ω) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let μ := (Module.finBasis ℝ E).addHaar
    let J := fun y => chartVolumeDensity (I := I) a ((extChartAt I a).symm y)
    let t := fun j => tensorL2ChartObservation g (N j) a hK ha Ω hΩ
      (tensorResolventL2 g 0 k f)
    ∃ F : Lp ℝ 2 (μ.restrict V), ∀ φ : 𝓓(V, ℝ),
      (∑ j, ∫ y in (V : Set E), J y * lineDeriv ℝ (φ : E → ℝ) y (v j) * t j y ∂μ) =
        -(∫ y in (V : Set E), φ y * F y ∂μ) := by
  exact exists_sum_tensorObservation_chartDensity_forcing g N v (tensorResolvent g 0 k f)
    a hK ha hi V Ω hΩ hL hVL hLΩ
