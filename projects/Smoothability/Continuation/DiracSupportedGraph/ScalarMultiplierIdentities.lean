import Continuation.DiracSupportedGraph.ScalarMultiplier
/-! Exact support and nested-cutoff identities on original smooth and completed sections. -/
noncomputable section
namespace IndexTheory.Index.HermitianScalarMultiplier
open Bundle Filter Function MeasureTheory
open HermitianSectionL2
open scoped Bundle Manifold ContDiff Topology ComplexConjugate
open scoped IndexTheory.Index.ComplexSmoothSections

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)

omit [UnitaryAtlas F V] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- A scalar cutoff introduces no support outside its own actual support. -/
theorem smoothMultiplier_tsupport_norm (s : SmoothL2 (F := F) (V := V) I μ) :
    tsupport (fun x => ‖toSection I μ (smoothMultiplier I μ hχ s) x‖) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx
  change χ x ≠ 0
  intro hz
  apply hx
  change ‖χ x • toSection I μ s x‖ = 0
  rw [hz, zero_smul, norm_zero]

omit [UnitaryAtlas F V] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- An outer cutoff equal to one on the actual section support fixes the original smooth section. -/
theorem smoothMultiplier_fixed_of_one_on_tsupport
    (s : SmoothL2 (F := F) (V := V) I μ)
    (he : ∀ x ∈ tsupport (fun x => ‖toSection I μ s x‖), χ x = 1) :
    smoothMultiplier I μ hχ s = s := by
  apply ContMDiffSection.ext
  intro x
  change χ x • toSection I μ s x = toSection I μ s x
  by_cases hx : x ∈ tsupport (fun x => ‖toSection I μ s x‖)
  · rw [he x hx, one_smul]
  · have hz : toSection I μ s x = 0 := norm_eq_zero.mp
      (image_eq_zero_of_notMem_tsupport (f := fun y => ‖toSection I μ s y‖) hx)
    rw [hz, smul_zero]

omit [UnitaryAtlas F V] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- Nested cutoffs agree literally on the original smooth carrier. -/
theorem smoothMultiplier_nested {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I μ) :
    smoothMultiplier I μ hη (smoothMultiplier I μ hχ s) = smoothMultiplier I μ hχ s :=
  smoothMultiplier_fixed_of_one_on_tsupport I μ hη _
    (fun x hx => he x (smoothMultiplier_tsupport_norm I μ hχ s hx))

/-- The actual completed nested-cutoff law follows from the same original dense smooth image. -/
theorem multiplierL2_nested {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : L2Space (F := F) (V := V) I μ) :
    multiplierL2 I μ hη (multiplierL2 I μ hχ u) = multiplierL2 I μ hχ u := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq ((multiplierL2 I μ hη).continuous.comp (multiplierL2 I μ hχ).continuous)
      (multiplierL2 I μ hχ).continuous)
  intro s
  simp only [Function.comp_apply, multiplierL2_smooth, smoothMultiplier_nested I μ hχ hη he]

/-- A smooth section with the proved support condition is fixed after the genuine L2 embedding. -/
theorem multiplierL2_fixed_smooth_of_one_on_tsupport
    (s : SmoothL2 (F := F) (V := V) I μ)
    (he : ∀ x ∈ tsupport (fun x => ‖toSection I μ s x‖), χ x = 1) :
    multiplierL2 I μ hχ (smoothEmbedding I μ s) = smoothEmbedding I μ s :=
  (multiplierL2_smooth I μ hχ s).trans
    (congrArg (smoothEmbedding I μ) (smoothMultiplier_fixed_of_one_on_tsupport I μ hχ s he))

end IndexTheory.Index.HermitianScalarMultiplier
