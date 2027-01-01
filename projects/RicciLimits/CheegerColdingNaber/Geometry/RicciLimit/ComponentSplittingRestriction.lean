/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.ComponentSplitting
import CheegerColdingNaber.Analysis.LinearAlgebra.TriangularPrefix

/-! Coordinate restrictions retain actual component splitting estimates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Any injectively selected coordinate family inherits the same actual
splitting tolerance, including an empty coordinate family. -/
theorem IsComponentSplittingOnBall.comp_embedding
    {g : SmoothRiemannianMetric I M} {l k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (hu : IsComponentSplittingOnBall g u o r ε)
    (e : Fin l ↪ Fin k) : IsComponentSplittingOnBall g (u ∘ e) o r ε := by
  refine ⟨hu.radius_pos, hu.tolerance_pos, hu.mass_ne_zero, hu.mass_ne_top,
    fun a => hu.smooth (e a), fun a => hu.harmonic (e a),
    fun a => hu.gradient (e a), ?_, fun a => hu.hessian (e a)⟩
  intro a b
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using hu.gram (e a) (e b)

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
  have hh := hu.comp_embedding ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have he : (fun a y => ∑ b : Fin l,
      A (Fin.castLE h a) (Fin.castLE h b) * u (Fin.castLE h b) y) =
      (fun a y => ∑ b : Fin k, A (Fin.castLE h a) b * u b y) := by
    funext a y
    exact congrFun (hA.mulVec_castLE h (fun b => u b y)) a
  rwa [he]
end DifferentialGeometry
