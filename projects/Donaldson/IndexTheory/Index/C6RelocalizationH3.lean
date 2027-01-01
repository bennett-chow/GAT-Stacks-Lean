import IndexTheory.Index.C6TransportedH3Piece
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.C6RelocalizationH3
open Bundle Set Filter Function MeasureTheory Manifold
open Spin4 MetricComplexTwoForm4 C6TransportedH3Piece
open HermitianSectionChartL2 HermitianSectionL2 HermitianSectionWordNormH3
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff ENNReal

local notation "R4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

omit [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] in
/-- The original finite partition reconstructs the actual arbitrary cutoff,
with the same target base and C6 bundle coordinates for every piece. -/
theorem c6_chart_partition_sum {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M univ) (c d : M) (χ : M → ℝ)
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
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

private theorem sum_norm_bound {J : Type*} [Fintype J] (K : J → ℝ)
    (hK : ∀ j, 0 ≤ K j) (N : ℝ≥0∞) (u : J → ℝ≥0∞)
    (hu : ∀ j, u j ≤ ENNReal.ofReal (K j) * N) :
    ∑ j, u j ≤ ENNReal.ofReal (1 + ∑ j, K j) * N := by
  calc
    ∑ j, u j ≤ ∑ j, ENNReal.ofReal (K j) * N := Finset.sum_le_sum (fun j _ => hu j)
    _ = ENNReal.ofReal (∑ j, K j) * N := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun j _ => hK j)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- Every genuine subordinate target chart of an original smooth section of
the C6 two-form bundle has every real-coordinate scalar W3,2 norm bounded by
the SAME original H3 norm. The constant precedes the section and the real
coordinate. The defining finite partition is summed exactly, without division
by any defining cutoff. -/
theorem exists_actual_cutoff_H3_bound_C6_realComp
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C6 (complexCore C).Fiber (b j)).baseSet)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (k : Bool × Fin 6),
      MemWkp 3 2 (fun y => realComp6 k (chartCoordinatesLinear I c d χ s y)) univ ∧
      iteratedWeakSobolevNorm 3 2 (fun y => realComp6 k (chartCoordinatesLinear I c d χ s y))
        univ ≤
        ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
          (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖ := by
  classical
  have hpieces := fun j => exists_c6_defining_piece_H3_bound
    C g ρ a b ha hb j c d hχ hχc hχd
  let K (j : J) : ℝ := (hpieces j).choose
  have hK : ∀ j, 0 < K j := fun j => (hpieces j).choose_spec.1
  have hsumpos : 0 < 1 + ∑ j, K j :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => (hK j).le))
  refine ⟨1 + ∑ j, K j, hsumpos, ?_⟩
  intro s k
  let f : J → E → ℝ := fun j y =>
    realComp6 k (chartCoordinatesLinear I c d (fun x => χ x * ρ j x) s y)
  have hf := fun j => (hpieces j).choose_spec.2 s k
  have heq : (fun y => realComp6 k (chartCoordinatesLinear I c d χ s y)) =
      fun y => ∑ j, f j y := by
    funext y
    exact (congrArg (realComp6 k) (congrFun (c6_chart_partition_sum C ρ c d χ s) y)).trans
      (map_sum (realComp6 k) _ _)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hm := MemWkp.finset_sum hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hn := wkpNorm_sum_le hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hs := sum_norm_bound K (fun j => (hK j).le)
    (ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb s‖)
    (fun j => iteratedWeakSobolevNorm 3 2 (f j) univ) (fun j => (hf j).2)
  exact ⟨(congrArg (fun u : E → ℝ => MemWkp 3 2 u univ) heq).mpr hm,
    (congrArg (fun u : E → ℝ => iteratedWeakSobolevNorm 3 2 u univ) heq).le.trans (hn.trans hs)⟩

/-- Real and imaginary parts are the real coordinates `(false, r)` and `(true, r)`. -/
private theorem re_im_of_realComp6 {X : Type*} (P : (X → ℝ) → Prop) (f : X → C6) (r : Fin 6)
    (h : ∀ k, P (fun y => realComp6 k (f y))) :
    P (fun y => (f y r).re) ∧ P (fun y => (f y r).im) :=
  ⟨h (false, r), h (true, r)⟩

/-- Order-three relocalization for the C6 two-form bundle `complexCore C` of a
spin-c cocycle: every genuine subordinate target chart of an original smooth
section has the real AND imaginary parts of each of its six complex
coordinates in W3,2, with norm bounded by one constant times the literal
original H3 norm. The constant precedes the section and the coordinate. -/
theorem exists_actual_cutoff_H3_bound_C6
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C6 (complexCore C).Fiber (b j)).baseSet)
    (c d : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
    (hχc : tsupport χ ⊆ (chartAt H c).source)
    (hχd : tsupport χ ⊆ (trivializationAt C6 (complexCore C).Fiber d).baseSet) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) (r : Fin 6),
      (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ∧
       iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).re) univ ≤
         ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
           (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖) ∧
      (MemWkp 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).im) univ ∧
       iteratedWeakSobolevNorm 3 2 (fun y => (chartCoordinatesLinear I c d χ s y r).im) univ ≤
         ENNReal.ofReal K * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
           (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖) := by
  have h0 := exists_actual_cutoff_H3_bound_C6_realComp C g ρ a b ha hb c d hχ hχc hχd
  refine ⟨h0.choose, h0.choose_spec.1, fun s r => ?_⟩
  exact re_im_of_realComp6
    (fun u : E → ℝ => MemWkp 3 2 u univ ∧ iteratedWeakSobolevNorm 3 2 u univ ≤
      ENNReal.ofReal h0.choose * ENNReal.ofReal ‖HermitianSectionH3.smoothEmbeddingH3
        (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb s‖)
    (chartCoordinatesLinear I c d χ s) r (fun k => h0.choose_spec.2 s k)

end IndexTheory.Index.C6RelocalizationH3
#lint- only unusedArguments simpNF checkType synTaut
