import Continuation.SpinCCompatibility.Donor.SectionCoordinates
import Mathlib.MeasureTheory.Function.L2Space
/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/
noncomputable section
namespace IndexTheory.Index.HermitianSectionLocalL2
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
open HermitianSectionL2
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]

lemma continuous_norm_section {s : ∀ x, V x}
    (hs : Continuous (fun x => TotalSpace.mk' F x (s x))) :
    Continuous (fun x => ‖s x‖) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hsc := (FiberBundle.continuousAt_section F x₀).mp hs.continuousAt
  apply hsc.norm.congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀)] with x hx
  exact (norm_trivializationAt x₀ x hx (s x)).symm

end IndexTheory.Index.HermitianSectionLocalL2
namespace IndexTheory.Index.HermitianSectionChartL2
open Bundle MeasureTheory HermitianSectionL2 HermitianSectionLocalL2
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [HermitianSectionL2.UnitaryAtlas F V]
  [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
theorem smoothL2_norm_eq_eLpNorm_norm
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (s : SmoothL2 (F := F) (V := V) I μ) :
    ‖s‖ = (eLpNorm (fun x => ‖toSection I μ s x‖) 2 μ).toReal := by
  have hmem : MemLp (fun x => ‖toSection I μ s x‖) 2 μ :=
    (continuous_norm_section (toSection I μ s).contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp
  have hsq := norm_smoothEmbedding_sq I μ s
  rw [(smoothEmbedding I μ).norm_map] at hsq
  rw [hsq, ← Lp.norm_toLp _ hmem, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, norm_norm]

end IndexTheory.Index.HermitianSectionChartL2
