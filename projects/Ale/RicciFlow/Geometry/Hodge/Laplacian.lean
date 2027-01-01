/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.CodifferentialComplex
import RicciFlow.Geometry.Hodge.H1Graph

/-!
# The actual positive geometric Hodge Laplacian

The operator is delta d + d delta in positive degrees and delta d in degree
zero. The actual Green identity identifies its pairing with the ordinary
normalized d/delta energy in every degree. Positivity of the actual smooth
L2 pairing gives strong-versus-weak equivalence and the closed/coclosed kernel
characterization. No frame, curvature, torsion, or positive dimension is needed.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The actual positive geometric Hodge Laplacian, with the degree-zero convention δd. -/
def hodgeLaplacian (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  match k with
  | 0 => (codifferentialLinear g 0).comp (exteriorDerivativeLinearMap (IM := I) 0)
  | k + 1 => (codifferentialLinear g (k + 1)).comp (exteriorDerivativeLinearMap (IM := I) (k + 1)) +
      (exteriorDerivativeLinearMap (IM := I) k).comp (codifferentialLinear g k)

variable [CompactSpace M]
/-- The actual Green identity for the Hodge Laplacian in every degree. -/
theorem l2Pairing_hodgeLaplacian (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) :
    l2Pairing g k (hodgeLaplacian g k α) β =
      l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative β) +
        l2Pairing g (k - 1) (codifferentialInDegree g k α) (codifferentialInDegree g k β) := by
  cases k with
  | zero =>
    change l2Pairing g 0 (codifferential g (exteriorDerivative α)) β =
      l2Pairing g 1 (exteriorDerivative α) (exteriorDerivative β) + l2Pairing g 0 0 0
    simp only [map_zero, add_zero]
    have h := l2Pairing_adjoint_pair g 0 β (exteriorDerivative α)
    change l2Pairing g 1 (exteriorDerivative β) (exteriorDerivative α) =
      l2Pairing g 0 β (codifferential g (exteriorDerivative α)) at h
    rw [l2Pairing_symm g _ β, ← h]
    exact l2Pairing_symm g _ _
  | succ k =>
    change l2Pairing g (k + 1)
      (codifferential g (exteriorDerivative α) + exteriorDerivative (codifferential g α)) β = _
    rw [map_add, LinearMap.add_apply]
    have hd := l2Pairing_adjoint_pair g (k + 1) β (exteriorDerivative α)
    have hc := l2Pairing_adjoint_pair g k (codifferential g α) β
    change l2Pairing g (k + 2) (exteriorDerivative β) (exteriorDerivative α) =
      l2Pairing g (k + 1) β (codifferential g (exteriorDerivative α)) at hd
    change l2Pairing g (k + 1) (exteriorDerivative (codifferential g α)) β =
      l2Pairing g k (codifferential g α) (codifferential g β) at hc
    rw [l2Pairing_symm g (codifferential g (exteriorDerivative α)) β, ← hd, hc,
      l2Pairing_symm g (exteriorDerivative β) (exteriorDerivative α)]
    rfl

/-- The actual smooth strong equation is equivalent to its geometric weak equation. -/
theorem hodgeLaplacian_eq_iff_pairing (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α F : DifferentialForm I M k) : hodgeLaplacian g k α = F ↔
      ∀ β : DifferentialForm I M k,
        l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative β) +
          l2Pairing g (k - 1) (codifferentialInDegree g k α) (codifferentialInDegree g k β) =
            l2Pairing g k F β := by
  constructor
  · intro h β
    rw [← l2Pairing_hodgeLaplacian, h]
  · intro h
    apply sub_eq_zero.mp
    apply (l2Pairing_nondegenerate g k).1
    intro β
    rw [map_sub, LinearMap.sub_apply, l2Pairing_hodgeLaplacian, h β, sub_self]

/-- The actual Hodge kernel consists exactly of closed and coclosed smooth forms. -/
theorem hodgeLaplacian_eq_zero_iff (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) : hodgeLaplacian g k α = 0 ↔
      And (exteriorDerivative α = 0) (codifferentialInDegree g k α = 0) := by
  constructor
  · intro h
    have he := l2Pairing_hodgeLaplacian g α α
    rw [h, map_zero, LinearMap.zero_apply] at he
    have hd := l2Pairing_self_nonneg g (exteriorDerivative α)
    have hc := l2Pairing_self_nonneg g (codifferentialInDegree g k α)
    constructor
    · apply (l2Pairing_self_eq_zero_iff g _).mp
      linarith
    · apply (l2Pairing_self_eq_zero_iff g _).mp
      linarith
  · rintro ⟨hd, hc⟩
    apply (hodgeLaplacian_eq_iff_pairing g α 0).mpr
    intro β
    simp only [hd, hc, map_zero, LinearMap.zero_apply, add_zero]
end DifferentialGeometry.DifferentialForm
