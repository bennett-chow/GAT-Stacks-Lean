import IndexTheory.Index.DenseContinuousChart
import IndexTheory.Index.HermitianSectionH3
import IndexTheory.Index.SpinorH2ChartL8Four
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
namespace IndexTheory.Index.H3ContinuousChart
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH3 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  [SecondCountableTopology F] [CompleteSpace F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
  (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hc : tsupport χ ⊆ (chartAt H c).source)
  (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
private local instance originalH3NormedSpace :
    NormedSpace ℂ (H3 (F := F) (V := V) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace (F := F) (V := V) I g ρ a b ha hb).toNormedSpace

/-- A genuine smooth sup estimate extends on the SAME original H3 density to
bounded continuous cutoff coordinates. The continuous values are identified
AE with the original L2 chart map using one smooth sequence and uniqueness of
pointwise limits on an L2-convergent subsequence. The estimate premise remains
explicit until its independent geometric producer is supplied. -/
theorem exists_unique_continuous_chart_of_sup_bound {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ∀ x, ‖chartCoordinatesLinear (F := F) (V := V) I c d χ (toSection (F := F) (V := V) I _ s) x‖ ≤
        K * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖) :
    ∃! T : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] (EuStd →ᵇ F),
      (∀ s x, T (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s) x =
        chartCoordinatesLinear (F := F) (V := V) I c d χ (toSection (F := F) (V := V) I _ s) x) ∧
      (∀ u, (T u : EuStd → F) =ᵐ[volume]
        (chartL2 (F := F) (V := V) I g c d hχ hc hd (inclusion (F := F) (V := V) I g ρ a b ha hb u) : EuStd → F)) ∧
      ‖T‖ ≤ K := by
  let e := smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb
  let f : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) →ₗ[ℂ] (EuStd →ᵇ F) :=
    { toFun := fun s => BoundedContinuousFunction.ofNormedAddCommGroup
        (chartCoordinatesLinear (F := F) (V := V) I c d χ (toSection (F := F) (V := V) I _ s))
        (chartCoordinates_contDiff (F := F) (V := V) I c d hχ hc hd (toSection (F := F) (V := V) I _ s)).continuous
        (K * ‖e s‖) (hbound s)
      map_add' := fun s t => by
        ext x
        exact congrFun ((chartCoordinatesLinear (F := F) (V := V) I c d χ).map_add (toSection (F := F) (V := V) I _ s) (toSection (F := F) (V := V) I _ t)) x
      map_smul' := fun z s => by
        ext x
        exact congrFun ((chartCoordinatesLinear (F := F) (V := V) I c d χ).map_smul z (toSection (F := F) (V := V) I _ s)) x }
  have hDense : DenseRange e := denseRange_smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb
  have hf : ∀ s, ‖f s‖ ≤ K * ‖e s‖ := fun s =>
    (BoundedContinuousFunction.norm_le (mul_nonneg hK (norm_nonneg _))).mpr (hbound s)
  let Q : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] Lp F 2 (volume : Measure EuStd) := (chartL2 (F := F) (V := V) I g c d hχ hc hd).comp (inclusion (F := F) (V := V) I g ρ a b ha hb)
  have heq (s) : (Q (e s) : EuStd → F) =ᵐ[volume] (f s : EuStd → F) := by
    change (chartL2 (F := F) (V := V) I g c d hχ hc hd (smoothEmbedding (F := F) (V := V) I _ s) : EuStd → F) =ᵐ[volume] _
    rw [chartL2_smoothEmbedding]
    exact (chartCoordinates_memLp (F := F) (V := V) I c d hχ hc hd (toSection (F := F) (V := V) I _ s)).coeFn_toLp
  exact @DenseContinuousChart.exists_unique_continuous_ae_extension
    (SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (H3 (F := F) (V := V) I g ρ a b ha hb) EuStd F
    inferInstance inferInstance inferInstance
    (originalH3NormedSpace (F := F) (V := V) I g ρ a b ha hb)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    volume e f Q hDense K hK hf heq

end IndexTheory.Index.H3ContinuousChart
#lint- only unusedArguments simpNF synTaut
