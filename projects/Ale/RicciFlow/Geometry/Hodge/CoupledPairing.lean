/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.CodifferentialComplex
import RicciFlow.Geometry.Hodge.FrameOperatorNorm
/-!
# Actual mixed-degree pairings and exact/coexact coupled tests

Pointwise Cauchy--Schwarz for a finite mixed-degree family uses the actual form
metrics and has no output-cardinality loss. On a compact boundaryless manifold,
exact/coexact orthogonality gives the bilinear coupled identity for arbitrary
smooth tests. In particular it remains valid for a common nonlinear weight;
no separate pointwise control of the two coupled summands is required.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Cauchy--Schwarz for actual mixed-degree form families with no output-cardinality loss. -/
theorem abs_sum_normalizedMetric_inner_le {σ : Type*} [Fintype σ]
    (g : SmoothRiemannianMetric I M) (p : σ → ℕ) (x : M)
    (a b : (i : σ) → TangentSpace I x [⋀^Fin (p i)]→L[ℝ] ℝ) :
    |∑ i, (normalizedMetric g (p i)).inner x (a i) (b i)| ≤
      Real.sqrt (∑ i, (normalizedMetric g (p i)).inner x (a i) (a i)) *
        Real.sqrt (∑ i, (normalizedMetric g (p i)).inner x (b i) (b i)) := by
  calc
    _ ≤ ∑ i, |(normalizedMetric g (p i)).inner x (a i) (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, Real.sqrt ((normalizedMetric g (p i)).inner x (a i) (a i)) *
        Real.sqrt ((normalizedMetric g (p i)).inner x (b i) (b i)) :=
      Finset.sum_le_sum fun i _ => abs_normalizedMetric_inner_le g (p i) x (a i) (b i)
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun i => normalizedMetric_inner_self_nonneg g (p i) x (a i))
      (fun i => normalizedMetric_inner_self_nonneg g (p i) x (b i))

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
/-- Genuine exact/coexact cross terms vanish for arbitrary coupled smooth tests. -/
theorem l2Pairing_codifferential_add_exteriorDerivative
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (R β : DifferentialForm I M (k + 1 + 1)) (s ζ : DifferentialForm I M k) :
    l2Pairing g (k + 1) (codifferential g R + exteriorDerivative s)
        (codifferential g β + exteriorDerivative ζ) =
      l2Pairing g (k + 1) (codifferential g R) (codifferential g β) +
        l2Pairing g (k + 1) (exteriorDerivative s) (exteriorDerivative ζ) := by
  have h₁ := l2Pairing_exteriorDerivative_codifferential_eq_zero g s β
  have h₂ := (l2Pairing_symm g (codifferential g R) (exteriorDerivative ζ)).trans
    (l2Pairing_exteriorDerivative_codifferential_eq_zero g ζ R)
  simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero, zero_add]
end DifferentialGeometry.DifferentialForm
