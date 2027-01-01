import IndexTheory.Index.CovectorCrossCoverH1Piece4
import IndexTheory.Index.CovectorOriginalChartJets4
import IndexTheory.Index.MetricCotangentFiniteRelocalization
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CovectorFiniteH1Relocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent CoulombPrincipalSymbol4
  CovectorChartZeroExtension4 CovectorOriginalChartJets4 CovectorCrossCoverH1Piece4
  Spin4.VariationWeitzenbock4 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι κ : Type*}
  (S : MetricCoframeCover g ι) (T : MetricCoframeCover g κ)
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- Literal finite reconstruction of the target real chart, without any
change of original partition or division by a cutoff. -/
theorem chartZero_partition_sum {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M univ) (c d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet)
    (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4) :
    (fun y => chartZeroVector T c d χ hχd α y r) =
      fun y => ∑ j, chartZeroVector T c d (χ*ρ j) (tsupport_mul_subset_left.trans hχd) α y r := by
  funext y
  have he := congrArg (fun z : C4 => (z r).re)
    (congrFun (MetricCotangentFiniteRelocalization.chart_partition_sum T ρ c d χ (T.fromRealForm α)) y)
  have hre := congrArg (fun v : R4 => v r) (chart_real_part T c d χ hχd α y)
  have hres (j : J) := congrArg (fun v : R4 => v r)
    (chart_real_part T c d (χ*ρ j) (tsupport_mul_subset_left.trans hχd) α y)
  change (chartCoordinatesLinear I c d χ (T.fromRealForm α) y r).re = _ at hre
  rw [← hre,he]
  let L : C4 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)
  change L (∑ j, chartCoordinatesLinear I c d (fun x => χ x * ρ j x) (T.fromRealForm α) y) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => hres j)

private theorem sum_bound {J : Type*} [Fintype J] (D : J → ℝ)
    (hD : ∀ j, 0 ≤ D j) (N : ℝ≥0∞) (u : J → ℝ≥0∞)
    (hu : ∀ j, u j ≤ ENNReal.ofReal (D j) * N) :
    ∑ j, u j ≤ ENNReal.ofReal (1 + ∑ j, D j) * N := by
  calc
    ∑ j, u j ≤ ∑ j, ENNReal.ofReal (D j) * N := Finset.sum_le_sum (fun j _ => hu j)
    _ = ENNReal.ofReal (∑ j, D j) * N := by
      rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _ => hD j)]
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

variable [I.Boundaryless] [CompactSpace M]
/-- Finite actual cross-cover assembly. This theorem states its local input
bounds explicitly; its SW consumer supplies them from proved Coulomb energy. -/
theorem exists_cutoff_bound_of_finite_local_bounds
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 S.complexCore.Fiber (b j)).baseSet)
    (N : SmoothRealOneForm (I := I) (M := M) → ℝ)
    (B : J → Fin 4 → ℝ) (hB : ∀ j r, 0 ≤ B j r)
    (hlocal : ∀ (α : SmoothRealOneForm (I := I) (M := M)) (j : J) (r : Fin 4),
      iteratedWeakSobolevNorm 1 2 (fun y => chartZeroVector S (a j) (b j) (ρ j) (hb j) α y r) univ ≤
        ENNReal.ofReal (B j r) * ENNReal.ofReal (N α))
    (c d : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hχc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hχd : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 T.complexCore.Fiber d).baseSet) :
    ∃ D : ℝ, 0 < D ∧ ∀ (α : SmoothRealOneForm (I := I) (M := M)) (r : Fin 4),
      MemWkp 1 2 (fun y => chartZeroVector T c d χ hχd α y r) univ ∧
      iteratedWeakSobolevNorm 1 2 (fun y => chartZeroVector T c d χ hχd α y r) univ ≤
        ENNReal.ofReal D * ENNReal.ofReal (N α) := by
  classical
  choose A hA hAb using fun j => exists_actual_cross_cover_H1_piece_bound S T
    (a j) (b j) c d χ (ρ j) hχc hχd (ha j) (hb j)
  let D (j : J) := A j * (1 + ∑ r, B j r)
  have hD (j : J) : 0 ≤ D j := mul_nonneg (hA j).le
    (add_nonneg zero_le_one (Finset.sum_nonneg (fun r _ => hB j r)))
  refine ⟨1+∑ j,D j,add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun j _ => hD j)),?_⟩
  intro α r
  let f (j : J) (y : E) := chartZeroVector T c d (χ*ρ j) (tsupport_mul_subset_left.trans hχd) α y r
  have hf (j : J) := hAb j α r
  have hp : (1:ℝ≥0∞)≤2 := by norm_num
  have hsum := wkpNorm_sum_le hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hmem := MemWkp.finset_sum hp isOpen_univ Finset.univ f (fun j _ => (hf j).1)
  have hpiece (j : J) : iteratedWeakSobolevNorm 1 2 (f j) univ ≤
      ENNReal.ofReal (D j) * ENNReal.ofReal (N α) := by
    have hs := sum_bound (B j) (hB j) (ENNReal.ofReal (N α))
      (fun q => iteratedWeakSobolevNorm 1 2
        (fun y => chartZeroVector S (a j) (b j) (ρ j) (hb j) α y q) univ) (hlocal α j)
    calc
      _ ≤ ENNReal.ofReal (A j) * (ENNReal.ofReal (1+∑ q,B j q) * ENNReal.ofReal (N α)) :=
        (hf j).2.trans (mul_le_mul_right hs _)
      _ = _ := by rw [ENNReal.ofReal_mul (hA j).le,mul_assoc]
  have heq := chartZero_partition_sum T ρ c d χ hχd α r
  refine ⟨(congrArg (fun u : E → ℝ => MemWkp 1 2 u univ) heq).mpr hmem,?_⟩
  exact (congrArg (fun u : E → ℝ => iteratedWeakSobolevNorm 1 2 u univ) heq).le.trans
    (hsum.trans (sum_bound D hD (ENNReal.ofReal (N α))
      (fun j => iteratedWeakSobolevNorm 1 2 (f j) univ) hpiece))

end IndexTheory.Index.CovectorFiniteH1Relocalization4
#print axioms IndexTheory.Index.CovectorFiniteH1Relocalization4.exists_cutoff_bound_of_finite_local_bounds
#lint- only unusedArguments simpNF synTaut
