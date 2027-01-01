import IndexTheory.Index.H3ContinuousChart
import IndexTheory.Index.HermitianH3DefiningSup
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option Elab.async false
namespace IndexTheory.Index.HermitianH3ActualContinuousChart
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH3 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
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

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [I.Boundaryless]
  [SecondCountableTopology F] [CompleteSpace F] in
private theorem chart_norm_of_fiber_bound
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχA : ∀ x, ‖χ x‖ ≤ A) (hs : ∀ x, ‖toSection I _ s x‖ ≤ B)
    (y : EuStd) : ‖chartCoordinatesLinear I c d χ (toSection I _ s) y‖ ≤ A * B := by
  change ‖pushed I c (cutoffCoordinates I d χ (toSection I _ s)) y‖ ≤ _
  by_cases hy : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) c
  · rw [pushed_apply_of_mem I c _ hy]
    let x := (extChartAt I c).symm (toEuclidean.symm y)
    change ‖χ x • HermitianSectionLocalL2.coordinates I (riemannianVolumeMeasure I M g) d s x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hχA x)
      ((HermitianSectionLocalL2.coordinates_norm_le I (riemannianVolumeMeasure I M g) d s x).trans
        (hs x)) (norm_nonneg _) hA
  · rw [pushed_apply_of_notMem I c _ hy,norm_zero]
    exact mul_nonneg hA hB

include hχ in
omit [SecondCountableTopology F] [CompleteSpace F] in
/-- The genuine global H3 fiber bound controls arbitrary cutoff coordinates;
this uses no reverse chart reconstruction and no Dirac operator. -/
theorem exists_actual_cutoff_sup_bound (hdim : Module.finrank ℝ E = 4) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ∀ x, ‖chartCoordinatesLinear (F := F) (V := V) I c d χ (toSection (F := F) (V := V) I _ s) x‖ ≤
        K * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖ := by
  have hg := HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := F) (V := V) I g ρ a b ha hb hdim
  have hbound := (HasCompactSupport.of_compactSpace χ).exists_bound_of_continuous hχ.continuous
  let B : ℝ := hbound.choose
  have hB : ∀ x, ‖χ x‖ ≤ B := hbound.choose_spec
  let A := max B 0
  have hA : 0 ≤ A := le_max_right _ _
  have hχA (x : M) : ‖χ x‖ ≤ A := (hB x).trans (le_max_left _ _)
  refine ⟨A * hg.choose,mul_nonneg hA hg.choose_spec.1,?_⟩
  intro s y
  have ht := chart_norm_of_fiber_bound (F := F) (V := V) I g c d s A
    (hg.choose * ‖smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s‖)
    hA (mul_nonneg hg.choose_spec.1 (norm_nonneg _)) hχA (hg.choose_spec.2 s) y
  exact ht.trans_eq (mul_assoc A hg.choose _).symm

/-- Every original finite-dimensional Hermitian H3 bundle in dimension four
has actual bounded-continuous supported charts, with original L2 AE agreement.
The uniform smooth estimate is proved here, rather than supplied as a premise. -/
theorem exists_actual_continuous_chart (hdim : Module.finrank ℝ E = 4) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃! T : H3 (F := F) (V := V) I g ρ a b ha hb →L[ℂ] (EuStd →ᵇ F),
        (∀ s x, T (smoothEmbeddingH3 (F := F) (V := V) I g ρ a b ha hb s) x =
          chartCoordinatesLinear (F := F) (V := V) I c d χ (toSection (F := F) (V := V) I _ s) x) ∧
        (∀ u, (T u : EuStd → F) =ᵐ[volume]
          (chartL2 (F := F) (V := V) I g c d hχ hc hd
            (inclusion (F := F) (V := V) I g ρ a b ha hb u) : EuStd → F)) ∧ ‖T‖ ≤ K := by
  have h := exists_actual_cutoff_sup_bound (F := F) (V := V) I g ρ a b ha hb c d hχ hdim
  exact ⟨h.choose,h.choose_spec.1,
    H3ContinuousChart.exists_unique_continuous_chart_of_sup_bound
      (F := F) (V := V) I g ρ a b ha hb c d hχ hc hd h.choose_spec.1 h.choose_spec.2⟩
end IndexTheory.Index.HermitianH3ActualContinuousChart
