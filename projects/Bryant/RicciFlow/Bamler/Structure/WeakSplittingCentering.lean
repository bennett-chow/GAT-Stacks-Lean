/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Constant translations preserve weak splitting

The heat-error identity uses the unconditional within-derivative rule
for subtracting a constant. No order, sign, or kernel assumptions are
needed beyond the original smooth weak-map contract.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Subtracting a constant preserves the entire extended heat error,
including within-time endpoint derivatives. No kernel laws are needed. -/
theorem splittingHeatError_sub_const
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) (u : ℝ → M → ℝ) (c : ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) :
    splittingHeatError g K T ε r p (fun t x => u t x - c) =
      splittingHeatError g K T ε r p u := by
  unfold splittingHeatError
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply lintegral_congr
  intro x
  rw [derivWithin_sub_const]
  have hus := splitting_component_contMDiff hu ht
  change ENNReal.ofReal |derivWithin (fun s => u s x) _ t -
    laplacian (LeviCivita (g t)) (g t) (fun y => u t y - c) x| = _
  rw [laplacian_sub_const (LeviCivita (g t)) (g t) c
    (fun y => hus.mdifferentiableAt (x := y) (by simp)) x]
  rfl

/-- Every constant coordinate translation of a weak splitting map
remains weak with exactly the same scale and tolerance. -/
theorem IsWeakSplittingMap.sub_const
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap g K T ε r p y) (v : Fin k → ℝ) :
    IsWeakSplittingMap g K T ε r p (fun i t x => y i t x - v i) := by
  refine ⟨fun i => (hy.smooth i).sub contMDiffOn_const, ?_, ?_⟩
  · intro i
    rw [splittingHeatError_sub_const g K T ε r p (y i) (v i) (hy.smooth i)]
    exact hy.heat i
  · intro i j
    rw [splittingGramError_sub_const g K T ε r p y v hy.smooth i j]
    exact hy.gram i j

end RicciFlow.Bamler.Structure
