import IndexTheory.Index.HermitianSectionScalarMultiplier
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.HermitianSupportedL2Pairing
open Bundle Filter Function MeasureTheory
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open scoped Manifold ContDiff Topology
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
  [SecondCountableTopology F] [CompleteSpace F]

/-- On the original completion, an actual chart-supported smooth cutoff in the
first slot makes the global pairing equal to the ordinary local pairing.
Both inputs are arbitrary original L2 elements. -/
theorem inner_multiplierL2_localL2 (b : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hb : tsupport χ ⊆ (trivializationAt F V b).baseSet)
    (u v : L2Space (F := F) (V := V) I μ) :
    inner ℂ (multiplierL2 I μ hχ u) v =
      inner ℂ (localL2 I μ b (multiplierL2 I μ hχ u)) (localL2 I μ b v) := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq ((multiplierL2 I μ hχ).continuous.inner continuous_const)
      (((localL2 I μ b).continuous.comp (multiplierL2 I μ hχ).continuous).inner
        continuous_const))
  intro s
  simp only [Function.comp_apply]
  rw [multiplierL2_smooth, localL2_smoothEmbedding]
  apply inner_localL2_of_supported
  intro x hx
  have hz : χ x = 0 := by
    by_contra hn
    exact hx (hb (subset_tsupport χ hn))
  simp only [smoothMultiplier_apply, hz, zero_smul]
end IndexTheory.Index.HermitianSupportedL2Pairing
