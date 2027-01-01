import Continuation.SignatureChartProbe.All

/-! An original rough resolvent eigenvector tested against an arbitrary compact chart scalar. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory TauCeti Smoothability DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology Distributions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (Ω : Opens E) (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K)
    (ht : (Ω : Set E) ⊆ (extChartAt I a).target) (φ : 𝓓(Ω, ℝ)) (f : TensorL2 0 k g)
    (s : ℝ) (hs : tensorResolventL2 g 0 k f = s • f) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let κ := chartTestPullback a ht φ
    let Bφ := tensor0SFieldSmulByFun ∞ (κ : M → ℝ) κ.contMDiff B
    s * inner ℝ f (SmoothCcTensor.toL2 (smoothCovariantFieldToTensor g k (roughLap0SField g Bφ))) =
      ∫ y in (Ω : Set E), chartVolumeDensity (I := I) a ((extChartAt I a).symm y) * φ y *
        tensorL2ChartObservation g B a hK ha Ω hΩ ((s - 1) • f) y
          ∂(Module.finBasis ℝ E).addHaar := by
  have h := (tensorResolventL2_chartTest_roughLap g B a hK ha Ω hΩ f φ).2
  dsimp only at h ⊢
  rw [hs, real_inner_smul_left] at h
  simpa only [sub_smul, one_smul] using h
