import Continuation.SignatureWeakFirst.All
import Continuation.SignaturePotentialResolvent.TensorResolvent

/-! Every native variational resolvent solution has the signed weak chart derivative. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff ENNReal Distributions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M)
    {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M)) (a : M) {K : Set M}
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) :
    let μ := (Module.finBasis ℝ E).addHaar
    ∃ (A : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
      (G : TensorH1Compl g 0 k →L[ℝ] Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)),
      (∀ S : SmoothCcTensorH1 g 0 k, A (S : TensorH1Compl g 0 k) =ᵐ[μ.restrict Ω]
        smoothTensorObservation g B S ∘ (extChartAt I a).symm) ∧
      ∀ f : TensorL2 0 k g, HasWeakFDerivOn μ Ω (A (tensorResolvent g 0 k f))
        (G (tensorResolvent g 0 k f)) := by
  obtain ⟨A, G, hAG, hw, _⟩ :=
    exists_weak_first_smoothTensorObservation_restriction g B a hK ha hi Ω hΩ
  exact ⟨A, G, fun S => (hAG S).1, fun f => hw (tensorResolvent g 0 k f)⟩
