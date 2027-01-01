import IndexTheory.Index.MetricComplexTwoFormCore4
import IndexTheory.Index.HermitianSectionDefiningH3Norm
import IndexTheory.Index.HermitianSectionChartReconstruction
import IndexTheory.Index.FiniteWordEmbeddings
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.MetricTwoFormH3WordReconstruction4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 HermitianSectionL2 HermitianSectionChartL2
open HermitianSectionH1 HermitianSectionH2 HermitianSectionH3
open FiniteWordEmbeddings OrderedWordNorm
open scoped Manifold ContDiff
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "D" => Fin (Module.finrank ℝ E4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem sum_bound {A : Type*} [Fintype A] (f : A → ℝ) (N : ℝ)
    (hf : ∀ z, f z ≤ N) : ∑ z, f z ≤ (Fintype.card A : ℝ)*N := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hf z))

/-- Actual defining words through order three reconstruct the unchanged H3 norm
of the metric C6 bundle. This uses only its literal graph and original L2
partition estimate, with no Dirac reverse estimate. -/
theorem exists_H3_norm_le_defining_words
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : SmoothL2 (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)) (N : ℝ),
      (∀ j, WordL2Bound 3 (chartCoordinatesLinear I (a j) (b j) (ρ j) (toSection I _ s)) N) →
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖ ≤ A*N := by
  classical
  have hrecAll := HermitianSectionChartReconstruction.exists_smooth_norm_le_sum_chart
    (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
  let B := hrecAll.choose
  have hB := hrecAll.choose_spec.1
  have hrec := hrecAll.choose_spec.2
  refine ⟨(∑ j, B j) + (Fintype.card (J × Option D) : ℝ) +
    (Fintype.card (J × (D × D)) : ℝ) + (Fintype.card (J × (D × (D × D))) : ℝ),?_,?_⟩
  · exact add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg (fun j _ => (hB j).le)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  intro s N hw
  have h0 j : ‖smoothChartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j)
      (ρ j).contMDiff (ha j) (hb j) s‖ ≤ N := by
    change ‖(chartCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j) (toSection I _ s)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw j 0 (by omega) ![]
  have h1 (ji : J × Option D) : ‖(HermitianSectionH1.graphMap
      (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s).snd ji‖ ≤ N := by
    rcases ji with ⟨j,i⟩
    cases i with
    | none => exact h0 j
    | some i =>
      change ‖(chartCoordinates_fderiv_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (toSection I _ s) (EuclideanSpace.single i 1)).toLp _‖ ≤ N
      rw [Lp.norm_toLp]
      exact hw j 1 (by omega) ![i]
  have h2 (ji : J × (D × D)) : ‖(HermitianSectionH2.graphMap
      (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s).snd ji‖ ≤ N := by
    rcases ji with ⟨j,i,k⟩
    change ‖(secondDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw j 2 (by omega) ![i,k]
  have h3 (ji : J × (D × (D × D))) : ‖(HermitianSectionH3.graphMap
      (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s).snd ji‖ ≤ N := by
    rcases ji with ⟨j,i,k,l⟩
    change ‖(thirdDerivativeCoordinates_memLp I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
      (toSection I _ s) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).toLp _‖ ≤ N
    rw [Lp.norm_toLp]
    exact hw j 3 (by omega) ![i,k,l]
  have hbase : ‖s‖ ≤ (∑ j, B j)*N := by
    calc
      ‖s‖ ≤ ∑ j, B j * ‖smoothChartL2 (F := C6) (V := (complexCore C).Fiber) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ := hrec s
      _ ≤ ∑ j, B j*N := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h0 j) (hB j).le)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hnorm := HermitianSectionDefiningH3Norm.smoothEmbeddingH3_norm_le_L2_add_definingJets
    (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s
  have hsum1 := sum_bound _ N h1
  have hsum2 := sum_bound _ N h2
  have hsum3 := sum_bound _ N h3
  exact hnorm.trans ((add_le_add (add_le_add (add_le_add hbase hsum1) hsum2) hsum3).trans_eq (by ring))

end IndexTheory.Index.MetricTwoFormH3WordReconstruction4
