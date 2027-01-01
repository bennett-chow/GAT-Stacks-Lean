/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.TriangularPrefix

/-! Coordinate restrictions retain actual component splitting estimates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The leading principal block of a positive lower triangular splitting
normalization supplies the corresponding prefix splitting. -/
theorem IsComponentSplittingOnBall.lowerTriangular_prefix
    {g : SmoothRiemannianMetric I M} {l k : ℕ} (h : l ≤ k) {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsLowerTriangular) (hpos : ∀ a, 0 < A a a)
    (hu : IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) o r ε) :
    (A.submatrix (Fin.castLE h) (Fin.castLE h)).IsLowerTriangular ∧
    (∀ a, 0 < A (Fin.castLE h a) (Fin.castLE h a)) ∧
    IsComponentSplittingOnBall g
      (fun a y => ∑ b : Fin l, A (Fin.castLE h a) (Fin.castLE h b) * u (Fin.castLE h b) y)
      o r ε := by
  refine ⟨fun a b hab => hA hab, fun a => hpos (Fin.castLE h a), ?_⟩
  have hh := hu.reindex ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have he : (fun a y => ∑ b : Fin l,
      A (Fin.castLE h a) (Fin.castLE h b) * u (Fin.castLE h b) y) =
      (fun a y => ∑ b : Fin k, A (Fin.castLE h a) b * u b y) := by
    funext a y
    exact congrFun (hA.mulVec_castLE h (fun b => u b y)) a
  rwa [he]
end DifferentialGeometry
