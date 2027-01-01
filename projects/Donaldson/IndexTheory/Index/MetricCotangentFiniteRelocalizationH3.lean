import IndexTheory.Index.TransportedH3Piece
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.MetricCotangentFiniteRelocalizationH3
open Bundle Set Filter Function MeasureTheory Manifold
open MetricComplexCotangent MetricCoefficientTransition
open HermitianSectionChartL2 HermitianSectionL2 HermitianSectionWordNormH3
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The original finite partition reconstructs the actual arbitrary cutoff,
with the same target base and bundle coordinates for every piece. -/
theorem chart_partition_sum {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M univ) (c d : M) (χ : M → ℝ)
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    chartCoordinatesLinear I c d χ s =
      fun y => ∑ j, chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y := by
  classical
  funext y
  change pushed I c (cutoffCoordinates I d χ s) y =
    ∑ j, pushed I c (cutoffCoordinates I d (fun x => χ x * ρ j x) s) y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · simp only [pushed_apply_of_mem I c _ hy, cutoffCoordinates]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    have hsum : ∑ j, ρ j ((extChartAt I c).symm (toEuclidean.symm y)) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ _)
    rw [hsum, mul_one]
  · simp only [pushed_apply_of_notMem I c _ hy, Finset.sum_const_zero]


private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

private theorem sum_norm_bound {J : Type*} [Fintype J] (C : J → ℝ)
    (hC : ∀ j, 0 ≤ C j) (N : ℝ≥0∞) (u : J → ℝ≥0∞)
    (hu : ∀ j, u j ≤ ENNReal.ofReal (C j) * N) :
    ∑ j, u j ≤ ENNReal.ofReal (1 + ∑ j, C j) * N := by
  calc
    ∑ j, u j ≤ ∑ j, ENNReal.ofReal (C j) * N := Finset.sum_le_sum (fun j _ => hu j)
    _ = ENNReal.ofReal (∑ j, C j) * N := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => hC j)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Every genuine subordinate target chart of an original smooth metric
cotangent section has scalar W3,2 norm bounded by the SAME original H3 norm.
The constant precedes the section and row. The defining finite partition is
summed exactly, without division by any defining cutoff. -/
theorem exists_actual_cutoff_H3_bound
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (r : Fin 4),
      MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ∧
      iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
          (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb s‖ := by
  classical
  have hpieces := fun j => TransportedH3Piece.exists_actual_defining_piece_H3_bound
    Q ρ a b ha hb j c d hχ hχc hχd
  let C (j : J) : ℝ := (hpieces j).choose
  have hC : ∀ j, 0 < C j := fun j => (hpieces j).choose_spec.1
  have hsumpos : 0 < 1 + ∑ j, C j :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => (hC j).le))
  refine ⟨1 + ∑ j, C j, hsumpos, ?_⟩
  intro s r
  let f : J → E → ℝ := fun j y =>
    (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y r).re
  have hf := fun j => (hpieces j).choose_spec.2 s r
  let L : C4 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)
  have heq : (fun y => (chartCoordinatesLinear I c d χ s y r).re) = fun y => ∑ j, f j y := by
    funext y
    exact (congrArg L (congrFun (chart_partition_sum Q ρ c d χ s) y)).trans (map_sum L _ _)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hm := MemWkp.finset_sum hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hn := wkpNorm_sum_le hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hs := sum_norm_bound C (fun j => (hC j).le)
    (ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3 (F := C4) (V := Q.complexCore.Fiber)
      I g ρ a b ha hb s‖)
    (fun j => iteratedWeakSobolevNorm 3 2 (f j) univ) (fun j => (hf j).2)
  exact ⟨(congrArg (fun u : E → ℝ => MemWkp 3 2 u univ) heq).mpr hm,
    (congrArg (fun u : E → ℝ => iteratedWeakSobolevNorm 3 2 u univ) heq).le.trans (hn.trans hs)⟩

end IndexTheory.Index.MetricCotangentFiniteRelocalizationH3
#lint- only unusedArguments simpNF checkType synTaut
