import Continuation.DiracSupportedGraph.ScalarMultiplier
import Mathlib.Topology.DenseEmbedding

/-! Source-only exact donor finite scalar partition identity on the actual L2
completion. No local-L2 representative or commutator identity is imported. -/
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


/-- Finite smooth partitions reconstruct the same completed section exactly. -/
theorem sum_multiplierL2 {J : Type*} [Fintype J]
    (ρ : J → M → ℝ) (hρ : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ j))
    (hsum : ∀ x, ∑ j, ρ j x = 1)
    (u : L2Space (F := F) (V := V) I μ) :
    ∑ j, multiplierL2 I μ (hρ j) u = u := by
  classical
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq (continuous_finsetSum _ (fun j _ => (multiplierL2 I μ (hρ j)).continuous))
      continuous_id)
  intro s
  simp only [id_eq, multiplierL2_smooth, ← map_sum]
  congr 1
  apply ContMDiffSection.ext
  intro x
  let ev : SmoothL2 (F := F) (V := V) I μ →ₗ[ℂ] V x :=
    { toFun := fun t => toSection I μ t x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev (∑ j, smoothMultiplier I μ (hρ j) s) = ev s
  rw [map_sum]
  change (∑ j, ρ j x • toSection I μ s x) = toSection I μ s x
  rw [← Finset.sum_smul, hsum, one_smul]

end IndexTheory.Index.HermitianScalarMultiplier
