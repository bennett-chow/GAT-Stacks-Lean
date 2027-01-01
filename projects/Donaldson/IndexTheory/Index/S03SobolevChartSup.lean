import IndexTheory.Index.HermitianSectionChartReconstruction
import Mathlib.Tactic.Linter

/-!
# S03 products: a sup bound for Codex chart coordinates

`norm_chartCoordinates_le`: with a cutoff `0 ≤ χ ≤ 1` supported in a trivialization and a
unitary bundle atlas, every chart coordinate of `χ s`
(`HermitianSectionChartL2.chartCoordinatesLinear I c d χ s`) is bounded by any bound `S` for the
fibre norm of `s`. Used for `sup u ≤ sup|s|` in Π1 and Π3.

Transplanted from the pi-products scout probe `scoutpi-9b`.
-/

noncomputable section
open Bundle Set
open IndexTheory.Index HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff

namespace IndexTheory.Index.S03SobolevChartSup

theorem norm_chartCoordinates_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] [VectorBundle ℝ F V] [UnitaryAtlas F V]
    (c d : M) {χ : M → ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hχd : tsupport χ ⊆ (trivializationAt F V d).baseSet)
    (s : ContMDiffSection I F ∞ V) {S : ℝ} (hS0 : 0 ≤ S) (hS : ∀ x, ‖s x‖ ≤ S)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ‖chartCoordinatesLinear I c d χ s y‖ ≤ S := by
  change ‖pushed I c (cutoffCoordinates I d χ s) y‖ ≤ S
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · rw [pushed_apply_of_mem I c _ hy,
      HermitianSectionChartReconstruction.norm_cutoffCoordinates I d hχ0 hχd s]
    calc _ ≤ 1 * S := mul_le_mul (hχ1 _) (hS _) (norm_nonneg _) zero_le_one
      _ = S := one_mul S
  · rw [pushed_apply_of_notMem I c _ hy, norm_zero]
    exact hS0

end IndexTheory.Index.S03SobolevChartSup
#lint- only unusedArguments simpNF checkType synTaut
