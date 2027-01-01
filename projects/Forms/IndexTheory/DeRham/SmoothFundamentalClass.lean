import IndexTheory.DeRham.DeRhamFundamentalClass
import IndexTheory.DeRham.OrientedBallIntegral
import IndexTheory.DeRham.SmoothLocalHomologyBall

/-! # The integration class has the local orientation characterization

The chart integral formula and the local homology dimension are proved here
from the manifold assumptions. Thus the constructed integration class maps to
the oriented simplex class at every sufficiently small oriented chart ball.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {m : ℕ}

section Integration
variable [Nontrivial E]

/-- The chart integration condition follows from oriented change of variables. -/
theorem chartIntegralFormula (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) : ChartIntegralFormula g o :=
  fun ψ _ _ hr η hsupp => ψ.integralTopForm_eq_integralSimplex g hr.le η hsupp

/-- A class whose periods are integration has the local orientation class at every ball. -/
theorem isSmoothFundamentalClass_of_periods (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) {μ : smoothSingularHomology I M (m + 1)}
    (hμ : ∀ η : (exteriorDerivativeLinearMap (IM := I) (M := M) (m + 1)).ker,
      kroneckerPairing I M (m + 1) (deRhamHom (m + 1) (closedFormToDeRham (m + 1) η)) μ =
        integralTopForm g o (η : DifferentialForm I M (m + 1))) :
    IsSmoothFundamentalClass o μ :=
  isSmoothFundamentalClass_of_kroneckerPairing_eq_integral g o hμ
    (chartIntegralFormula g o) (localHomologyOneDim o)

end Integration

/-- The constructed integration class is a smooth fundamental class, without
separate local-homology or chart-integration assumptions. -/
theorem isSmoothFundamentalClass_deRhamTopFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) :
    IsSmoothFundamentalClass o (deRhamTopFundamentalClass g o) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_eq_succ o.dimension_eq
  exact isSmoothFundamentalClass_of_periods g o (kroneckerPairing_deRhamTopFundamentalClass g o)

/-- Every compact oriented manifold of positive dimension admits a smooth fundamental class. -/
theorem exists_isSmoothFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) :
    ∃ μ : smoothSingularHomology I M (m + 1), IsSmoothFundamentalClass o μ :=
  ⟨deRhamTopFundamentalClass g o, isSmoothFundamentalClass_deRhamTopFundamentalClass g o⟩

end IndexTheory.DeRham
