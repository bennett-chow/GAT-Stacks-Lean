/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakQuantitativeStratum

/-! # The actual integral preparation set for quantitative stratification -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The set S of Lem_quant_strat_preparation: actual delta-selfsimilar
points at radius r excluding both weak (k+1)-splitting and static weak
(k-1)-splitting at tolerance epsilon. Signed subtraction retains k=0,1. -/
def splittingPreparationSet {J : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) J) (K : KernelFunction M)
    (δ ε r : ℝ) (k : ℕ) : Set (M × ℝ) :=
  {z | IsAlmostSelfsimilar S K z.2 δ r z.1 ∧
    ¬ IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) + 1) ∧
    ¬ (IsAlmostStatic S K z.2 ε r z.1 ∧
      IsWeaklySplit S.base.metric K z.2 ε r z.1 ((k : ℤ) - 1))}

/-- At any intermediate selfsimilar scale, an integral stratum point
belongs to the preparation set, with the original coordinates and kernel. -/
theorem mem_splittingPreparationSet_of_mem_weakQuantitativeStratum
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {δ ε r r₁ : ℝ} {r₂ : ℝ≥0∞} {k : ℕ} {z : M × ℝ}
    (hz : z ∈ weakQuantitativeStratum S K ε k r₁ r₂)
    (hr₁ : r₁ < r) (hr₂ : ENNReal.ofReal r < r₂)
    (hs : IsAlmostSelfsimilar S K z.2 δ r z.1) (hδε : δ ≤ ε) (hε : ε < 1) :
    z ∈ splittingPreparationSet S K δ ε r k := by
  have hse := hs.mono hδε hε
  refine ⟨hs, fun hw => (hz.2 r hr₁ hr₂).1 ⟨hse, hw⟩, ?_⟩
  rintro ⟨hstatic, hw⟩
  exact (hz.2 r hr₁ hr₂).2 ⟨hse, hstatic, hw⟩

end RicciFlow.Bamler.Structure
