/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakMaurerCartan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weak MC coefficients in a specified abstract Lie algebra

The specified inner product core supplies the coefficient norm without changing
the underlying additive group. A genuine Lie algebra equivalence to the canonical
tangent algebra transports the distributional equation, including its sign.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set LieGroup
open scoped Manifold ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P]

/-- The ordinary antisymmetric distributional MC equation in the specified
abstract Lie algebra and coefficient norm. -/
def HasWeakMaurerCartanEquationOn (omega : P → P →L[ℝ] L) (U : Set P) (μ : Measure P) : Prop :=
  ∀ u v : P, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ y, (fderiv ℝ φ y u) • omega y v - (fderiv ℝ φ y v) • omega y u ∂μ) =
      ∫ y, φ y • ⁅omega y u, omega y v⁆ ∂μ

variable [FiniteDimensional ℝ L]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A specified actual Lie equivalence transports the weak coefficient equation
to the canonical tangent-valued equation; no compatibility is supplied separately. -/
theorem HasWeakMaurerCartanEquationOn.comp_tangentEquiv
    {omega : P → P →L[ℝ] L} {U : Set P} {μ : Measure P}
    (h : HasWeakMaurerCartanEquationOn omega U μ)
    (j : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G) :
    LieGroup.HasWeakMaurerCartanEquationOn (I := I) (G := G)
      (fun x => j.toLinearEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (omega x)) U μ := by
  let e : L ≃L[ℝ] GroupLieAlgebra I G := j.toLinearEquiv.toContinuousLinearEquiv
  have hj (a b : L) : tangentBracket (I := I) (G := G) (e a) (e b) = e ⁅a, b⁆ :=
    (j.map_lie a b).symm
  intro u v φ hφ hc hs
  change (∫ y, (fderiv ℝ φ y u) • e (omega y v) -
    (fderiv ℝ φ y v) • e (omega y u) ∂μ) =
    ∫ y, φ y • tangentBracket (I := I) (G := G) (e (omega y u)) (e (omega y v)) ∂μ
  simp_rw [hj, ← e.map_smul, ← e.map_sub]
  rw [e.integral_comp_comm, e.integral_comp_comm, h u v φ hφ hc hs]

end LieAlgebra
