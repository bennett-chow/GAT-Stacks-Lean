/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorInner.CoordinateNorm
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

/-! # Uniform conversion from a reference tensor norm to chart components

One reference-frame constant controls every covariant tensor rank, with its rank
appearing as a power. This is the order-zero norm conversion; it does not turn
covariant derivatives into ordinary coordinate derivatives.
-/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator ChartedSpace IsManifold

namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- On a compact fixed-chart set, the reference metric determines one positive
frame bound C, before every rank, point, and tensor. Each rank-r component is
bounded by C^r times the actual reference Riemannian tensor norm. -/
theorem exists_compact_chart_component_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ (chartAt E α).target) :
    ∃ C > 0, ∀ (r : ℕ) (y : E), y ∈ K →
      ∀ (A : Tensor0SSpace r 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) α).symm y))
        (s : Fin r → Fin (Module.finrank ℝ E)),
      |A (fun j => chartBasisVecFiber (I := 𝓘(ℝ, E)) α (s j)
          ((extChartAt 𝓘(ℝ, E) α).symm y))| ≤
        C ^ r * Real.sqrt (normSq0S g ((extChartAt 𝓘(ℝ, E) α).symm y) r A) := by
  let F : E → ℝ := fun y => ∑ i : Fin (Module.finrank ℝ E),
    Real.sqrt (chartGramOnE g α i i y)
  have hF : ContinuousOn F (chartAt E α).target := by
    apply continuousOn_finsetSum
    intro i _
    exact Real.continuous_sqrt.comp_continuousOn
      (by simpa using (chartGramOnE_contDiffOn g α i i).continuousOn)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hF.mono hKU)
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun r y hy A s => ?_⟩
  have hframe (i : Fin (Module.finrank ℝ E)) :
      Real.sqrt (g.inner ((extChartAt 𝓘(ℝ, E) α).symm y)
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) α i ((extChartAt 𝓘(ℝ, E) α).symm y))
        (chartBasisVecFiber (I := 𝓘(ℝ, E)) α i ((extChartAt 𝓘(ℝ, E) α).symm y))) ≤ C := by
    change Real.sqrt (chartGramOnE g α i i y) ≤ C
    have hi : Real.sqrt (chartGramOnE g α i i y) ≤ F y :=
      Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (chartGramOnE g α j j y))
        (Finset.mem_univ i)
    exact hi.trans ((hB (mem_image_of_mem F hy)).trans (by
      dsimp [C]
      linarith [le_max_left B 0]))
  have hp : (∏ j : Fin r, Real.sqrt (g.inner ((extChartAt 𝓘(ℝ, E) α).symm y)
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α (s j) ((extChartAt 𝓘(ℝ, E) α).symm y))
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α (s j) ((extChartAt 𝓘(ℝ, E) α).symm y)))) ≤ C ^ r := by
    calc
      _ ≤ ∏ _j : Fin r, C := Finset.prod_le_prod₀
        (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hframe (s j))
      _ = C ^ r := by simp
  exact (abs_apply_le_norm0S g _ r A _).trans
    ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end DifferentialGeometry.Tensor0SBundle
