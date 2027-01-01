/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Pairing

/-!
# The actual codifferential complex and exact/coexact orthogonality

On a compact boundaryless Riemannian manifold, geometric integration by parts
and positivity of the actual form L² pairing prove that the Levi-Civita
codifferential squares to zero. The existing exterior derivative squares to
zero independently. Exact and coexact smooth forms are L² orthogonal, so their
sum satisfies Pythagoras and vanishes only when both terms vanish.

These statements concern the actual smooth differential operators. They do not
assert existence of harmonic representatives, Hodge decomposition, closed range,
or a Hilbert completion of the smooth form spaces.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual Levi-Civita codifferential squares to zero on a compact manifold. -/
theorem codifferential_sq (g : SmoothRiemannianMetric I M) {k : ℕ}
    (β : DifferentialForm I M (k + 1 + 1)) :
    codifferential g (codifferential g β) = 0 := by
  apply (integral_normalizedMetric_self_eq_zero_iff g _).mp
  rw [← integral_normalizedMetric_exteriorDerivative_of_compact g _ (codifferential g β),
    ← integral_normalizedMetric_exteriorDerivative_of_compact g _ β,
    exteriorDerivative_sq]
  simp

/-- Adjacent actual codifferential linear maps compose to zero. -/
theorem codifferentialLinear_comp_eq_zero (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (codifferentialLinear g k).comp (codifferentialLinear g (k + 1)) = 0 := by
  ext β x v
  have h := congrArg (fun α : DifferentialForm I M k => α x v) (codifferential_sq g β)
  exact h

/-- Actual exact and coexact smooth forms of the same degree are L² orthogonal. -/
theorem l2Pairing_exteriorDerivative_codifferential_eq_zero
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    l2Pairing g (k + 1) (exteriorDerivative α) (codifferential g β) = 0 := by
  have h := (l2Pairing_adjoint_pair g (k + 1)) (exteriorDerivative α) β
  change l2Pairing g (k + 1 + 1) (exteriorDerivative (exteriorDerivative α)) β =
    l2Pairing g (k + 1) (exteriorDerivative α) (codifferential g β) at h
  rw [exteriorDerivative_sq, map_zero, LinearMap.zero_apply] at h
  exact h.symm

/-- Pythagoras for the actual exact and coexact summands. -/
theorem l2Pairing_add_exteriorDerivative_codifferential_self
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    l2Pairing g (k + 1) (exteriorDerivative α + codifferential g β)
        (exteriorDerivative α + codifferential g β) =
      l2Pairing g (k + 1) (exteriorDerivative α) (exteriorDerivative α) +
        l2Pairing g (k + 1) (codifferential g β) (codifferential g β) := by
  have h := l2Pairing_exteriorDerivative_codifferential_eq_zero g α β
  have h' := (l2Pairing_symm g (codifferential g β) (exteriorDerivative α)).trans h
  simp only [map_add, LinearMap.add_apply, h, h', add_zero, zero_add]

/-- An exact form and a coexact form sum to zero exactly when each vanishes. -/
theorem exteriorDerivative_add_codifferential_eq_zero_iff
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    exteriorDerivative α + codifferential g β = 0 ↔
      And (exteriorDerivative α = 0) (codifferential g β = 0) := by
  constructor
  · intro hzero
    have he := l2Pairing_add_exteriorDerivative_codifferential_self g α β
    rw [hzero, map_zero] at he
    have ha := l2Pairing_self_nonneg g (exteriorDerivative α)
    have hb := l2Pairing_self_nonneg g (codifferential g β)
    constructor
    · apply (l2Pairing_self_eq_zero_iff g _).mp
      linarith
    · apply (l2Pairing_self_eq_zero_iff g _).mp
      linarith
  · rintro ⟨ha, hb⟩
    rw [ha, hb, add_zero]

end DifferentialGeometry.DifferentialForm
