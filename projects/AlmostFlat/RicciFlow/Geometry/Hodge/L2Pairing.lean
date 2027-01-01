/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.GreenIdentity
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The actual L² pairing of smooth differential forms

On a compact manifold the normalized pointwise metric is integrable on every
pair of smooth forms. Integration gives a symmetric positive nondegenerate real
bilinear form. Definiteness uses the proved positivity of Riemannian volume on
nonempty open sets: a continuous nonnegative squared norm with integral zero
vanishes everywhere.

For a boundaryless model, the actual exterior derivative and Levi-Civita
codifferential form an adjoint pair for these bilinear forms in adjacent degrees.
No norm instance on smooth sections is installed, and no existing operator norm
on alternating maps is identified with this integrated pairing. Completion and
closed extensions of the differential operators remain separate constructions.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm

open Integral.Measure Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual normalized pairing of smooth forms is integrable on a compact manifold. -/
theorem integrable_normalizedMetric_inner (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) :
    Integrable (fun x => (normalizedMetric g k).inner x (α x) (β x))
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
  Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (contMDiff_normalizedMetric_inner g α β).continuous isClosed_closure.isCompact


/-- The integrated squared norm detects the zero smooth form,
not only its almost-everywhere class. -/
theorem integral_normalizedMetric_self_eq_zero_iff (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) :
    (∫ x, (normalizedMetric g k).inner x (α x) (α x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 ↔ α = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc := (contMDiff_normalizedMetric_inner g α α).continuous
  have hi := integrable_normalizedMetric_inner g α α
  have hn : ∀ x, 0 ≤ (normalizedMetric g k).inner x (α x) (α x) := by
    intro x
    by_cases hx : α x = 0
    · simp [hx]
    · exact ((normalizedMetric g k).pos x (α x) hx).le
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hzero
    have heq := (hc.ae_eq_iff_eq (μ := μ) continuous_zero).mp hae
    apply ContMDiffSection.ext
    intro x
    by_contra hx
    have hp := (normalizedMetric g k).pos x (α x) hx
    have hz := congrFun heq x
    exact hp.ne' hz
  · rintro rfl
    simp


/-- The actual geometric L² pairing, bundled as a real bilinear form on smooth forms. -/
def l2Pairing (g : SmoothRiemannianMetric I M) (k : ℕ) :
    LinearMap.BilinForm ℝ (DifferentialForm I M k) where
  toFun α :=
    { toFun := fun β => ∫ x, (normalizedMetric g k).inner x (α x) (β x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)
      map_add' := fun β γ => by
        simp only [DifferentialForm.add_apply, map_add]
        exact integral_add (integrable_normalizedMetric_inner g α β)
          (integrable_normalizedMetric_inner g α γ)
      map_smul' := fun c β => by
        simp only [DifferentialForm.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  map_add' α β := by
    ext γ
    change (∫ x, (normalizedMetric g k).inner x ((α + β) x) (γ x) ∂_) = _
    simp only [DifferentialForm.add_apply, map_add, _root_.add_apply]
    exact integral_add (integrable_normalizedMetric_inner g α γ)
      (integrable_normalizedMetric_inner g β γ)
  map_smul' c α := by
    ext β
    change (∫ x, (normalizedMetric g k).inner x ((c • α) x) (β x) ∂_) = _
    simp only [DifferentialForm.smul_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    exact integral_const_mul c _

@[simp]
theorem l2Pairing_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) :
    l2Pairing g k α β = ∫ x, (normalizedMetric g k).inner x (α x) (β x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) := rfl

/-- Symmetry of the actual integrated form pairing. -/
theorem l2Pairing_symm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) : l2Pairing g k α β = l2Pairing g k β α := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (normalizedMetric g k).symm x (α x) (β x)

/-- The actual L² squared norm is nonnegative. -/
theorem l2Pairing_self_nonneg (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) : 0 ≤ l2Pairing g k α α := by
  apply integral_nonneg
  intro x
  by_cases hx : α x = 0
  · simp [hx]
  · exact ((normalizedMetric g k).pos x (α x) hx).le

/-- Definiteness of the actual L² bilinear form. -/
theorem l2Pairing_self_eq_zero_iff (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) : l2Pairing g k α α = 0 ↔ α = 0 :=
  integral_normalizedMetric_self_eq_zero_iff g α

/-- A nonzero smooth form has strictly positive actual L² squared norm. -/
theorem l2Pairing_self_pos (g : SmoothRiemannianMetric I M) {k : ℕ}
    {α : DifferentialForm I M k} (hα : α ≠ 0) : 0 < l2Pairing g k α α :=
  lt_of_le_of_ne (l2Pairing_self_nonneg g α)
    (Ne.symm (mt (l2Pairing_self_eq_zero_iff g α).mp hα))

/-- The actual L² pairing separates smooth forms in both arguments. -/
theorem l2Pairing_nondegenerate (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (l2Pairing g k).Nondegenerate := by
  constructor
  · intro α hα
    exact (l2Pairing_self_eq_zero_iff g α).mp (hα α)
  · intro α hα
    exact (l2Pairing_self_eq_zero_iff g α).mp (hα α)

/-- The actual geometric differential and codifferential are adjoint in adjacent degrees. -/
theorem l2Pairing_adjoint_pair [I.Boundaryless] (g : SmoothRiemannianMetric I M) (k : ℕ) :
    LinearMap.IsAdjointPair (l2Pairing g k) (l2Pairing g (k + 1))
      (exteriorDerivativeLinearMap (IM := I) (M := M) k) (codifferentialLinear g k) := by
  intro α β
  exact integral_normalizedMetric_exteriorDerivative_of_compact g α β

end DifferentialGeometry.DifferentialForm
