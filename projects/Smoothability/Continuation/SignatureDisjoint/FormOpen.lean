import Continuation.SignatureDeRhamLocal.Coordinates
import Continuation.SignatureDeRhamComplex.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Tangent

/-! Restriction along an open inclusion on original forms. -/
noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

universe u v w

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

theorem formCoord_apply_congr {x₀ z : M} {F G : M → E [⋀^Fin k]→L[ℝ] ℝ} (h : F z = G z) :
    formCoord I x₀ F z = formCoord I x₀ G z :=
  congrArg (fun L : E [⋀^Fin k]→L[ℝ] ℝ =>
    L.compContinuousLinearMap ((trivializationAt E (TangentSpace I) x₀).symmL ℝ z)) h

/-- Restriction of forms along an inclusion `W' ≤ W` of open subsets. -/
def restrictIncl {W W' : Opens M} (h : W' ≤ W) (n : ℕ) :
    DifferentialForm I W n →ₗ[ℝ] DifferentialForm I W' n :=
  pullbackLinearMap (Opens.inclusion h) (contMDiff_inclusion h) n

theorem restrictIncl_apply {W W' : Opens M} (h : W' ≤ W) {n : ℕ} (α : DifferentialForm I W n)
    (q : W') : restrictIncl I h n α q = extendByZero I α q := by
  rw [extendByZero_of_mem I α (h q.2)]
  apply ContinuousAlternatingMap.ext
  intro v
  change α (Opens.inclusion h q) (fun i => mfderiv I I (Opens.inclusion h) q (v i)) = _
  simp only [TauCeti.Manifold.mfderiv_inclusion_apply]
  rfl

variable [BoundarylessManifold I M]

theorem exteriorDerivative_restrictIncl {W W' : Opens M} (h : W' ≤ W) {n : ℕ}
    (α : DifferentialForm I W n) :
    exteriorDerivative (restrictIncl I h n α) = restrictIncl I h (n + 1) (exteriorDerivative α) :=
  (exteriorDerivative_pullback (Opens.inclusion h) (contMDiff_inclusion h) α).symm
end IndexTheory.DeRham
