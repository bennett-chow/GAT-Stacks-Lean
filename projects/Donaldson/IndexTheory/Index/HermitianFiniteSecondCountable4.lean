import IndexTheory.Index.HermitianSectionChartReconstruction
import IndexTheory.Index.HermitianSectionH4
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Second countability of the SAME original finite Hermitian graph completions.
The base is proved by the existing finite-chart norm reconstruction; all higher
spaces retain their original closed-subspace topology and norm. -/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.HermitianFiniteSecondCountable4
open Bundle MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

private theorem secondCountable_of_finite_maps
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SecondCountableTopology Y]
    {J : Type*} [Fintype J] (T : J → X →L[ℂ] Y)
    (C : J → ℝ) (hC : ∀ j, 0 ≤ C j)
    (h : ∀ x, ‖x‖ ≤ ∑ j, C j * ‖T j x‖) : SecondCountableTopology X := by
  classical
  let A : X →L[ℂ] (J → Y) := ContinuousLinearMap.pi T
  let K : NNReal := ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => hC j)⟩
  have hA : ∀ x, ‖x‖ ≤ (K : ℝ) * ‖A x‖ := by
    intro x
    calc
      ‖x‖ ≤ ∑ j, C j * ‖T j x‖ := h x
      _ ≤ ∑ j, C j * ‖A x‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (A x) j) (hC j))
      _ = (K : ℝ) * ‖A x‖ := by change (∑ j, C j * ‖A x‖) = (∑ j, C j) * ‖A x‖; exact (Finset.sum_mul ..).symm
  exact (A.isUniformEmbedding_of_bound hA).isEmbedding.secondCountableTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [UnitaryAtlas F V]
  (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
private local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

include ρ a b ha hb in
/-- The literal original L2 completion embeds into its finite family of actual
Euclidean cutoff L2 charts, so its inherited topology is second countable. -/
theorem originalL2_secondCountable :
    SecondCountableTopology (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) := by
  obtain ⟨C, hC, h⟩ := HermitianSectionChartReconstruction.exists_norm_le_sum_chart
    (F := F) (V := V) I g ρ a b ha hb
  exact secondCountable_of_finite_maps
    (fun j => chartL2 (F := F) (V := V) I g (a j) (b j)
      (ρ j).contMDiff (ha j) (hb j)) C (fun j => (hC j).le) h

/-- The first original finite graph has its original induced topology. -/
theorem originalH1_secondCountable :
    SecondCountableTopology (HermitianSectionH1.H1 (F := F) (V := V) I g ρ a b ha hb) := by
  let := originalL2_secondCountable (F := F) (V := V) I g ρ a b ha hb
  let : SecondCountableTopology (HermitianSectionH1.GraphAmbient (F := F) (V := V) (J := J) I g) := by
    unfold HermitianSectionH1.GraphAmbient
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The second original finite graph retains the same lower graph factor. -/
theorem originalH2_secondCountable :
    SecondCountableTopology (HermitianSectionH2.H2 (F := F) (V := V) I g ρ a b ha hb) := by
  let := originalH1_secondCountable (F := F) (V := V) I g ρ a b ha hb
  let : SecondCountableTopology (HermitianSectionH2.GraphAmbient (F := F) (V := V) (J := J) I g ρ a b ha hb) := by
    unfold HermitianSectionH2.GraphAmbient
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The third original finite graph retains its original Hilbert topology. -/
theorem originalH3_secondCountable :
    SecondCountableTopology (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) := by
  let := originalH2_secondCountable (F := F) (V := V) I g ρ a b ha hb
  let : SecondCountableTopology (HermitianSectionH3.GraphAmbient (F := F) (V := V) (J := J) I g ρ a b ha hb) := by
    unfold HermitianSectionH3.GraphAmbient
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- The literal fourth graph completion, without changing its norm or carrier. -/
theorem originalH4_secondCountable :
    SecondCountableTopology (HermitianSectionH4.H4 (F := F) (V := V) I g ρ a b ha hb) := by
  let := originalH3_secondCountable (F := F) (V := V) I g ρ a b ha hb
  let : SecondCountableTopology (HermitianSectionH4.GraphAmbient (F := F) (V := V) (J := J) I g ρ a b ha hb) := by
    unfold HermitianSectionH4.GraphAmbient
    infer_instance
  exact TopologicalSpace.Subtype.secondCountableTopology _

end IndexTheory.Index.HermitianFiniteSecondCountable4
