import Continuation.SignatureLocalEnergy.All

/-! A compact scalar observation retains the exact local L² energy of each smooth input. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

example (g : SmoothRiemannianMetric I M) {k : ℕ} (B : Tensor0SField ∞ k (I := I) (M := M))
    (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet)
    (hi : ∀ x ∈ K, I.IsInteriorPoint x) (Ω V : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (hV : IsCompact (closure (V : Set E)))
    (hVO : closure (V : Set E) ⊆ Ω) :
    ∃ T : TensorH1Compl g 0 k →L[ℝ] Lp ℝ 2 ((Module.finBasis ℝ E).addHaar.restrict V),
      IsCompactOperator T ∧ ∀ S : SmoothCcTensorH1 g 0 k,
        ‖T (S : TensorH1Compl g 0 k)‖ ^ 2 = ∫ y in (V : Set E),
          (smoothTensorObservation g B S ((extChartAt I a).symm y)) ^ 2
            ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨T, hc, he⟩ :=
    exists_compact_smoothTensorObservation_restriction g B a hK ha hi Ω V hΩ hV hVO
  refine ⟨T, hc, fun S => ?_⟩
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [he S] with y hy
  rw [hy, Real.norm_eq_abs, sq_abs]
  rfl
